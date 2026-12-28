//! WIT to TypeScript declaration (.d.ts) code generator.
//!
//! Generates idiomatic, strongly-typed TypeScript definitions for WIT worlds,
//! exported functions, records, variants, enums, and imported interfaces.

use perry_contract::names::{TsNames, to_camel_case, to_pascal_case};
use perry_contract::types::{Contract, Input, Scalar, convert};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, codes};
use std::{collections::HashSet, fmt::Write as _};
use wit_parser::{Function, Resolve, Type, TypeDefKind, World, WorldItem, WorldKey};

fn type_to_ts(names: &TsNames<'_>, input: Input) -> String {
    convert(
        names.resolve,
        input,
        &mut (),
        &|(), id| names.name(id),
        &|(), contract| match contract {
            Contract::Alias(ty) => ty,
            Contract::Scalar(Scalar::Bool) => "boolean".into(),
            Contract::Scalar(Scalar::Integer(domain)) if domain.bits() == 64 => "bigint".into(),
            Contract::Scalar(_) => "number".into(),
            Contract::String | Contract::Char => "string".into(),
            Contract::ErrorContext => "Error | unknown".into(),
            Contract::Resource { id, .. } => names.name(id).unwrap_or_else(|| "unknown".into()),
            Contract::Bytes => "Uint8Array".into(),
            Contract::ByteStream => "ReadableStream<Uint8Array>".into(),
            Contract::Future(ty) => format!("Promise<{}>", ty.unwrap_or_else(|| "void".into())),
            Contract::List(ty) => format!("Array<{ty}>"),
            Contract::Option(ty) => format!("{ty} | null"),
            Contract::Result { ok, err } => {
                let ok = ok.map(|ty| format!("; value: {ty}")).unwrap_or_default();
                let err = err.map(|ty| format!("; error: {ty}")).unwrap_or_default();
                format!("{{ ok: true{ok} }} | {{ ok: false{err} }}")
            }
            Contract::Tuple(items) => {
                format!("[{}]", items.join(", "))
            }
            Contract::Record(fields) => {
                let mut out = String::from("{\n");
                for (name, ty) in fields {
                    let _ = writeln!(out, "  {}: {ty};", to_camel_case(name));
                }
                out.push('}');
                out
            }
            Contract::Flags(flags) => {
                let mut out = String::from("{\n");
                for flag in &flags.flags {
                    let _ = writeln!(out, "  {}?: boolean;", to_camel_case(&flag.name));
                }
                out.push('}');
                out
            }
            Contract::Enum(e) => e
                .cases
                .iter()
                .map(|case| format!("\"{}\"", case.name))
                .collect::<Vec<_>>()
                .join(" | "),
            Contract::Variant(_, cases) => {
                let mut out = String::new();
                for (name, payload) in cases {
                    let _ = write!(out, "\n  | {{ tag: \"{name}\"");
                    if let Some(ty) = payload {
                        let _ = write!(out, "; val: {ty}");
                    }
                    out.push_str(" }");
                }
                out
            }
            Contract::Unsupported(_) => "unknown".into(),
        },
    )
}

pub(crate) fn has_bytes(resolve: &Resolve, ty: &Type) -> bool {
    let mut live = wit_parser::LiveTypes::default();
    live.add_type(resolve, ty);
    live.iter()
        .any(|id| matches!(resolve.types[id].kind, TypeDefKind::List(Type::U8)))
}
fn outbound_ts(names: &TsNames<'_>, ty: &Type) -> String {
    let ordinary = type_to_ts(names, Input::Reference(*ty));
    if has_bytes(names.resolve, ty) {
        format!("import(\"./world\").WitInput<{ordinary}>")
    } else {
        ordinary
    }
}

#[derive(Clone, Copy)]
enum Completion {
    Direct,
    Async,
    Either,
}

impl Completion {
    fn of(function: &Function) -> Self {
        if function.kind.is_async() {
            Self::Async
        } else {
            Self::Direct
        }
    }

    fn result(
        self,
        resolve: &Resolve,
        ty: Option<Type>,
        render: impl FnOnce(Type) -> String,
    ) -> String {
        let value = ty.map_or_else(|| "void".into(), render);
        if ty.is_some_and(|ty| perry_contract::is_future(resolve, ty)) {
            return value;
        }
        match self {
            Self::Direct => value,
            Self::Async => format!("Promise<{value}>"),
            Self::Either => format!("({value}) | Promise<{value}>"),
        }
    }
}

/// A result export accepts the tagged result or the success payload.
fn export_results(
    names: &TsNames<'_>,
    function: &Function,
    completion: Completion,
) -> (String, Option<String>) {
    let render = |ty| completion.result(names.resolve, ty, |t| outbound_ts(names, &t));
    let payload = function
        .result
        .and_then(|ty| perry_contract::result_type(names.resolve, ty))
        .map(|r| render(r.ok));
    (render(function.result), payload)
}

fn export_return_ts(names: &TsNames<'_>, func: &Function) -> String {
    let (result, payload) = export_results(names, func, Completion::of(func));
    match payload {
        Some(value) => format!("{result} | {value}"),
        None => result,
    }
}

fn implementation_signature(
    names: &TsNames<'_>,
    function: &Function,
    completion: Completion,
) -> String {
    let mut params = String::from("(");
    emit_params(&mut params, names, function);
    params.push_str(") => ");
    let (result, payload) = export_results(names, function, completion);
    match payload {
        Some(value) => format!("({params}{result}) | ({params}{value})"),
        None => format!("{params}{result}"),
    }
}

fn wit_result_to_ts(names: &TsNames<'_>, func: &Function) -> String {
    Completion::of(func).result(names.resolve, func.result, |ty| {
        type_to_ts(names, Input::Reference(ty))
    })
}

const SUPPORT_TYPES: &str = "/** Outbound byte lists accept UTF-8 text; inbound values remain Uint8Array. */\ndeclare const __witResourceBrand: unique symbol;\nexport interface WitResource { readonly [__witResourceBrand]: true; }\nexport type WitInput<T> = T extends WitResource ? T : T extends Uint8Array ? string | Uint8Array : T extends ReadableStream<Uint8Array> ? T : T extends Promise<infer U> ? Promise<WitInput<U>> : T extends object ? { [K in keyof T]: WitInput<T[K]> } : T;\nexport type u8 = number;\nexport type s8 = number;\nexport type u16 = number;\nexport type s16 = number;\nexport type u32 = number;\nexport type s32 = number;\nexport type u64 = bigint;\nexport type s64 = bigint;\n\n";

fn world_type_declarations(names: &TsNames<'_>) -> String {
    let mut out = String::new();
    for (id, _) in &names.resolve.types {
        if names.types.contains(&id) {
            emit_type_def(names, id, &mut out);
        }
    }
    out
}

/// Generates TypeScript declarations (.d.ts) for a given WIT world.
pub(super) fn generate_world_declarations(resolve: &Resolve, world: &World) -> Result<String> {
    let exports = perry_contract::export_names::implementations(resolve, world);
    perry_contract::export_names::ClaimedNames::validate(&exports)
        .map_err(|error| Diagnostic::new(codes::CONTRACT_MISMATCH, error.to_string()))?;
    let names = &TsNames::new(resolve, world);
    let mut out = String::new();

    let _ = write!(
        out,
        "/**\n * Auto-generated TypeScript definitions for WIT world `{}`.\n * Generated by Perry-WIT SDK compiler.\n */\n\n{SUPPORT_TYPES}{}/* =========================================================================\n * Exported Component Functions (Implement and export in your TypeScript file)\n * ========================================================================= */\n\n",
        world.name,
        world_type_declarations(names),
    );

    for (key, item) in &world.exports {
        match item {
            WorldItem::Function(func) => {
                let export_name = match key {
                    WorldKey::Name(name) => name,
                    WorldKey::Interface(_) => &func.name,
                };
                let ts_func_name = to_camel_case(export_name);
                let ret_ty = export_return_ts(names, func);
                let _ = write!(
                    out,
                    "/**\n * WIT export: `{export_name}`\n */\nexport declare function {ts_func_name}("
                );
                emit_params(&mut out, names, func);
                let _ = writeln!(
                    out,
                    "): {ret_ty};\nexport type {}Fn = {};\n",
                    to_pascal_case(export_name),
                    implementation_signature(names, func, Completion::of(func)),
                );
            }
            WorldItem::Interface { id, .. } => {
                let iface = &resolve.interfaces[*id];
                let iface_name = match key {
                    WorldKey::Name(n) => to_pascal_case(n),
                    WorldKey::Interface(_) => iface
                        .name
                        .as_deref()
                        .map(to_pascal_case)
                        .unwrap_or_else(|| "ExportedInterface".to_string()),
                };

                let _ = writeln!(out, "export namespace {iface_name} {{");
                for (_, func) in &iface.functions {
                    let ts_name = to_camel_case(&func.name);
                    let ret_ty = export_return_ts(names, func);
                    let _ = write!(out, "  export function {ts_name}(");
                    emit_params(&mut out, names, func);
                    let _ = writeln!(out, "): {ret_ty};");
                }
                out.push_str("}\n\n");
            }
            _ => {}
        }
    }

    out.push_str(
        "export interface ComponentImplementation {\n  readonly [name: string]: unknown;\n",
    );
    for item in exports {
        let entry = item.entry;
        let opt = if entry.is_command() { "?" } else { "" };
        let _ = writeln!(
            out,
            "  {}{opt}: {};",
            item.name,
            implementation_signature(names, entry.function, Completion::Either),
        );
    }
    out.push_str("}\n");
    Ok(out)
}

/// Ambient modules expose typed host functions and interface-local type names.
pub(super) fn generate_import_declarations(resolve: &Resolve, world: &World) -> String {
    let names = &TsNames::new(resolve, world);
    let mut out = String::new();
    let mut emitted = HashSet::new();
    for (imported, (key, id)) in [(true, &world.imports), (false, &world.exports)]
        .into_iter()
        .flat_map(|(imported, items)| {
            perry_contract::world_interfaces(items).map(move |entry| (imported, entry))
        })
    {
        if !emitted.insert(key) {
            continue;
        }
        let module = serde_json::Value::String(resolve.name_world_key(key));
        let interface = &resolve.interfaces[id];
        let mut live = wit_parser::LiveTypes::default();
        live.add_interface(resolve, id);
        let mut declarations: Vec<_> = live.iter().filter_map(|id| names.name(id)).collect();
        declarations.sort();
        declarations.dedup();
        // A JSON string literal is a valid TypeScript module specifier.
        let _ = writeln!(out, "declare module {module} {{");
        for name in &declarations {
            let _ = writeln!(out, "  type {name} = import(\"./world\").{name};");
        }
        for (name, id) in &interface.types {
            let local = to_pascal_case(name);
            let target = type_to_ts(names, Input::Reference(Type::Id(*id)));
            if has_bytes(names.resolve, &Type::Id(*id)) {
                let _ = writeln!(
                    out,
                    "  export type {local}Input = import(\"./world\").WitInput<{target}>;"
                );
            }
            if local == target {
                let _ = writeln!(out, "  export {{ type {target} }};");
            } else {
                let _ = writeln!(out, "  export type {local} = {target};");
            }
        }
        for (resource, id) in perry_contract::interface_resources(resolve, id) {
            for &operation in perry_contract::ResourceOperation::for_interface(!imported) {
                let (param, ty, result) = operation.signature(id);
                let name = operation.name(resource);
                let ts = |ty| type_to_ts(names, Input::Reference(ty));
                let result = result.map_or_else(|| "void".into(), ts);
                if matches!(operation, perry_contract::ResourceOperation::Drop) {
                    out.push_str("  /** Dispose an owned resource. Aliases become invalid. */\n");
                }
                let _ = writeln!(
                    out,
                    "  export function {name}({param}: {}): {result};",
                    ts(ty)
                );
            }
        }
        if imported {
            for function in interface.functions.values() {
                let _ = write!(out, "  export function {}(", to_camel_case(&function.name));
                emit_function_params(&mut out, names, function, outbound_ts);
                let _ = writeln!(out, "): {};", wit_result_to_ts(names, function));
            }
        }
        out.push_str("}\n\n");
    }
    out
}

fn emit_params(out: &mut String, names: &TsNames<'_>, function: &Function) {
    emit_function_params(out, names, function, |names, ty| {
        type_to_ts(names, Input::Reference(*ty))
    });
}

fn emit_function_params(
    out: &mut String,
    names: &TsNames<'_>,
    function: &Function,
    type_to_ts: fn(&TsNames<'_>, &Type) -> String,
) {
    for (index, param) in function.params.iter().enumerate() {
        if index != 0 {
            out.push_str(", ");
        }
        let name = to_camel_case(&param.name);
        let name = if crate::is_identifier(&name) {
            name
        } else {
            format!("_{name}")
        };
        let _ = write!(out, "{name}: {}", type_to_ts(names, &param.ty));
    }
}

fn emit_type_def(names: &TsNames<'_>, type_id: wit_parser::TypeId, out: &mut String) {
    let Some(type_name) = names.name(type_id) else {
        return;
    };
    let td = &names.resolve.types[type_id];
    if has_bytes(names.resolve, &Type::Id(type_id)) {
        let _ = writeln!(out, "export type {type_name}Input = WitInput<{type_name}>;");
    }
    match &td.kind {
        TypeDefKind::Resource => {
            let _ = write!(
                out,
                "export declare class {type_name} {{ private constructor(); [Symbol.dispose](): void; readonly [__witResourceBrand]: true; private readonly __witResource: never; }}\n\n"
            );
        }
        TypeDefKind::Record(_)
        | TypeDefKind::Enum(_)
        | TypeDefKind::Variant(_)
        | TypeDefKind::Type(_)
        | TypeDefKind::List(_)
        | TypeDefKind::Option(_)
        | TypeDefKind::Tuple(_)
        | TypeDefKind::Flags(_)
        | TypeDefKind::Result(_)
        | TypeDefKind::Future(_)
        | TypeDefKind::Stream(_) => {
            let value = type_to_ts(names, Input::Definition(type_id));
            if matches!(td.kind, TypeDefKind::Record(_) | TypeDefKind::Flags(_)) {
                let _ = write!(out, "export interface {type_name} {value}\n\n");
            } else {
                let _ = write!(out, "export type {type_name} = {value};\n\n");
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unreferenced_sibling_interfaces_do_not_prefix_world_type_names() {
        let wit_code = r#"
package test:multi@0.1.0;

interface alpha {
    record parameters {
        url: string,
    }
    record product {
        name: string,
    }
    fetch: func(params: parameters) -> list<product>;
}

interface beta {
    record parameters {
        token: string,
    }
    record product {
        id: u32,
    }
}

world alpha-worker {
    import alpha;
    use alpha.{parameters, product};
    export run: func(params: parameters) -> list<product>;
}
"#;
        let mut resolve = Resolve::default();
        let package = resolve.push_source("world.wit", wit_code).unwrap();
        let world = resolve
            .select_world(&[package], Some("alpha-worker"))
            .unwrap();
        let world_dts = generate_world_declarations(&resolve, &resolve.worlds[world]).unwrap();
        assert!(world_dts.contains("export interface Parameters {"));
        assert!(world_dts.contains("export interface Product {"));
        assert!(!world_dts.contains("TestMulti010AlphaParameters"));
        assert!(!world_dts.contains("TestMulti010AlphaProduct"));

        let import_dts = generate_import_declarations(&resolve, &resolve.worlds[world]);
        assert!(import_dts.contains("type Parameters = import(\"./world\").Parameters;"));
        assert!(import_dts.contains("export { type Parameters };"));
        assert!(import_dts.contains("export function fetch(params: Parameters): Array<Product>;"));
    }
}
