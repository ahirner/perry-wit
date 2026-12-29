//! Facts from normalized HIR and WIT declarations.
use rustc_hash::FxHashMap as HashMap;
mod construction;
mod layout;
mod postings;
pub(crate) mod relation;
pub(crate) mod solve;
pub(crate) mod types;

#[cfg(test)]
mod tests {
    use super::types::{TemplateId, Ty, TyKind, TypeTable};
    use crate::Absence;
    use perry_hir::types::Type as HirType;
    use perry_mir::join::Monotone;
    use pliron::context::Context;
    use std::collections::BTreeMap;

    #[test]
    fn type_table_canonical_unions_and_joins() {
        let ctx = Context::new();
        let mut table = TypeTable::new(&ctx);

        let u1 = table.union(&[Ty::STRING, Ty::NUMBER]);
        let u2 = table.union(&[Ty::NUMBER, Ty::STRING, Ty::NUMBER]);
        assert_eq!(u1, u2);

        let u3 = table.union(&[u1, Ty::VOID]);
        let u4 = table.union(&[Ty::VOID, u2]);
        assert_eq!(u3, u4);

        assert_eq!(table.union(&[Ty::BOTTOM, Ty::NUMBER]), Ty::NUMBER);
        assert_eq!(table.union(&[Ty::NUMBER, Ty::NEVER]), Ty::NUMBER);

        let absent = table.union(&[Ty::NULL, Ty::VOID]);
        assert_eq!(
            table.strip_nullish(absent),
            (Ty::NEVER, Some(Absence::Both)),
            "lost an absent alternative"
        );

        let (defined, abs) = table.strip_nullish(u3);
        assert_eq!(defined, u1);
        assert_eq!(abs, Some(Absence::Undefined));

        let without_undef = table.exclude_absences(u3, Absence::Undefined);
        assert_eq!(without_undef, u1);

        let f1 = table.func(super::types::FuncIdentity::Static(TemplateId(1)));
        let f2 = table.func(super::types::FuncIdentity::Static(TemplateId(2)));
        assert_ne!(f1, f2);
        let nullable_fn = table.union(&[f1, Ty::NULL]);
        let mixed = table.union(&[f1, Ty::STRING]);
        use super::types::{Body, Need, Storage};
        let function_set = |ty| {
            matches!(
                table
                    .decide(table.alternatives(&ty), Need::Store)
                    .storage.present,
                Storage::Composite(body,_) if matches!(*body, Body::Functions{..})
            )
        };
        assert!(function_set(nullable_fn));
        assert!(!function_set(absent));
        assert!(!function_set(mixed));

        let captures = Some((1, true));
        let pattern = table.regex(perry_mir::RegexShape {
            global: Some(true),
            captures,
        });
        let single = table.regex(perry_mir::RegexShape {
            global: Some(false),
            captures,
        });
        let common = table.regex(perry_mir::RegexShape {
            global: None,
            captures,
        });
        let optional = table.union(&[single, Ty::VOID, pattern]);
        let (defined, absent) = table.strip_nullish(optional);
        assert_eq!(absent, Some(Absence::Undefined));
        let shapes = table
            .alternatives(&defined)
            .iter()
            .map(|&id| match table.kind(id) {
                TyKind::Regex(shape) => shape,
                _ => panic!("lost a regular expression"),
            })
            .reduce(Monotone::join)
            .unwrap();
        assert_eq!(table.regex(shapes), common);

        let a = table.property("a", Ty::NUMBER, false);
        let b = table.property("b", Ty::STRING, false);
        let o1 = table.object(&[b, a], None);
        let o2 = table.object(&[a, b], None);
        assert_ne!(o1, o2);

        let nullable = table.union(&[Ty::NULL, o1]);
        let pending = table.promise_rejecting(Ty::NULL, Ty::NUMBER);
        let resolved = table.promise_rejecting(nullable, Ty::STRING);
        let joined = table.promise_rejecting(nullable, u1);
        let both = table.union(&[pending, resolved]);
        assert_eq!(table.union(&[resolved, pending]), both);
        let (values, reasons): (Vec<_>, Vec<_>) = table
            .alternatives(&both)
            .iter()
            .map(|&id| match table.kind(id) {
                TyKind::Promise(value, reason) => (value, reason),
                _ => panic!("lost a promise"),
            })
            .unzip();
        let value = table.union(&values);
        let reason = table.union(&reasons);
        assert_eq!(table.promise_rejecting(value, reason), joined);

        let hir_u = HirType::Union(vec![HirType::String, HirType::Number, HirType::Void]);
        let interned = table.intern_hir(&ctx, &hir_u, true);
        assert_eq!(interned, u3);

        // Verify name interning roundtrips cleanly across many distinct identifiers.
        for i in 0..200u32 {
            let name = format!("prop_{i}");
            let id = table.intern_name(&name);
            assert_eq!(table.intern_name(&name), id);
        }
        for i in 0..200u32 {
            let name = format!("prop_{i}");
            let id = table.intern_name(&name);
            assert_eq!(table.name_str(id), name);
        }
    }

    #[test]
    fn engine_resolves_core_generics_storage_and_classes() {
        let empty_sources = BTreeMap::new();
        let empty_foreign = Default::default();
        let samples = [
            (
                "add.ts",
                "function add(a: number, b: number): number { return a + b; } export function run(): number { return add(1, 2); }",
            ),
            (
                "generic.ts",
                "function id<T>(x: T): T { return x; } export function run(): number { return id(42); }",
            ),
            (
                "class.ts",
                "class Box { constructor(value) { this.value = value; } get() { return this.value; } } console.log(new Box(2).get(), new Box('a').get());",
            ),
            (
                "closure.ts",
                "function make() { let v; const set = (s) => { v = s; }; set('hi'); return v.length; } console.log(make());",
            ),
            (
                "destructured_param.js",
                "function area({ w, h }) { return w * h; } function second([, b]) { return b; } console.log(area({ w: 2, h: 3 }), second([1, 2]));",
            ),
            // No function is called, so each compiles on its own, `this` on any receiver.
            (
                "uncalled_this.ts",
                "function f(this: any): number { return this.x; } console.log(2);",
            ),
            (
                "nullish_record_fields.ts",
                "function pick<O>(o: O) { const { x } = o; return check(x); } function check<T>(v: T) { return v === undefined ? 1 : 's'; } function mutate<S>(s: S) { if (s.items) s.items.push(2); else s.items = [1]; } const n: number = pick({ x: undefined }); const state = { items: undefined }; mutate(state); const override = { payload: null }; const merged = { payload: { a: 1 }, ...override }; console.log(n, state.items.length, merged.payload);",
            ),
        ];
        for (name, src) in samples {
            let mut ctx = Context::new();
            let module = crate::lower_sources(&mut ctx, src, name, &empty_sources, &empty_foreign)
                .unwrap_or_else(|e| panic!("{name} failed: {e}"));
            assert!(
                !pliron_control::functions(pliron::op::Op::get_operation(&module), &ctx).is_empty(),
                "{name}: expected emitted functions or classes"
            );
        }
    }
}
