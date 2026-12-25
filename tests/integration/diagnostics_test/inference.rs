use super::*;

#[test]
fn return_annotations_resolve_block_scoped_types() -> anyhow::Result<()> {
    crate::node_oracle::assert_numbers(
        r#"
        type Out = string;
        function wrap<T>(value: T) {
            type Box = { value: T };
            const make = <T>(tag: T): Box => ({ value });
            return make<boolean>(true).value;
        }
        export function copy(n: number) {
            const base = { a: n, b: "x" };
            type Base = typeof base;
            const copy = (): Base => ({ a: base.a + 1, b: base.b });
            return copy().a;
        }
        export function run(n: number) {
            type Out = number;
            function make(): Pair { return { left: n, right: n + 1 }; }
            const sum = (p: Pair): Out => p.left + p.right;
            interface Pair { left: Out; right: Out }
            return sum(make()) + wrap(n) + wrap("ab").length;
        }"#,
        &[("run", &[4.0], 15.0), ("copy", &[4.0], 5.0)],
    )
}

#[test]
fn unannotated_parameters_need_evidence_from_statically_known_calls() -> anyhow::Result<()> {
    let local = "function inc(x) { return x + 1; } export function run(n:number):number { return inc(6) + inc(n); }";
    let typed = local.replace("inc(x)", "inc(x: number)");
    assert_eq!(
        perry_wit::compile_core(local, "local.ts")?,
        perry_wit::compile_core(&typed, "local.ts")?
    );
    let mixed = "function make<T>(x:T) { return {value:x}; } function get(x) { return x.value; } export function run(n:number):number { return get(make(n)) + get(make('wide')).length; }";
    let mut program = crate::core_program::Program::new(mixed);
    assert_eq!(program.number("run", 7.0), 11.0);
    let recursive = "function first(x) { return next(x); } function next(x:number):number { return x ? first(x-1) : 7; } export function run(n:number):number { return first(n); }";
    let mut program = crate::core_program::Program::new(recursive);
    assert_eq!(program.number("run", 4.0), 7.0);
    let callbacks = r#"
        function inc(x) { return x + 1; }
        function size(x) { return x.length; }
        export function run(n: number): number {
            const indexes = [[n], [2]].map(row => row.map(v => inc(v))[0]);
            const words: (string | null)[] = ["abc", null];
            const lengths = words.map(function(word, index, group: (string | null)[]) {
                if (word === null) return 0;
                const width = size(word);
                return width + inc(index + group.length);
            });
            return 100 * indexes[0] + 10 * indexes[1] + lengths[0] + lengths[1];
        }"#;
    let mut program = crate::core_program::Program::new(callbacks);
    assert_eq!(program.number("run", 4.0), 536.0);
    let self_recursive = "function loop(x) { return x ? loop(x-1) : 0; } export function run():number { return loop(3); }";
    let mut program = crate::core_program::Program::new(self_recursive);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 0.0);
    let exported =
        "export function id(x) { return x; } export function run(): number { return id(1); }";
    let error = perry_wit::compile_core(exported, "closed.ts")
        .err()
        .context("expected an unresolved exported parameter")?;
    assert_eq!(error.primary().code(), codes::MISSING_TYPE_ANNOTATION);
    let excess = "function id(x) { return x; } export function run():number { let n=1; return id(1, ++n) + [n].map(v => id(v, v))[0]; }";
    let mut program = crate::core_program::Program::new(excess);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 3.0);
    let uncalled = "export function run(n:number):number { const f = (x) => x.y(); return n; }";
    let mut program = crate::core_program::Program::new(uncalled);
    assert_eq!(program.number("run", 3.0), 3.0);
    Ok(())
}

#[test]
fn named_generic_functions_specialize_through_aliases_and_builtin_callbacks() -> anyhow::Result<()>
{
    for body in ["const f=double; return f(3);", "return [3].map(double)[0];"] {
        let source = format!(
            "function double<T>(x:T) {{return x*2;}} export function run():number {{ {body} }}"
        );
        let mut program = crate::core_program::Program::new(&source);
        assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 6.0);
    }
    let structural = r#"
        type Q = number;
        type Id<X> = X;
        function keep<Q>(x: Id<Q>): Q { return x; }
        interface Page<Q> { items: Q[] }
        type Source<P> = { next: number, page: { items: P[] } };
        type Cursor<Q> = { page: Page<Q>, next: number };
        function at<Q>(cursor: Cursor<Q>): Q { return cursor.page.items[cursor.next]; }
        function first<T>(items: T[]): T { return at({ page: { items }, next: 0 }); }
        function apply<T>(items: T[], show: (item: T) => string) {
            return items.map(show).join(',');
        }
        function label(n: number) { return 'n' + n; }
        export function run(): number {
            const cursor: Source<string> = { next: 1, page: { items: ['a','b'] } };
            if (keep(at(cursor)) !== 'b') return -1;
            if (first<string>(['a','b']) !== 'a') return 0;
            if (apply<number>([1,2], label) !== 'n1,n2') return 1;
            return apply([3,4], label) === 'n3,n4' ? 2 : 3;
        }
    "#;
    let mut program = crate::core_program::Program::new(structural);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 2.0);
    let unused = "function id<T>(x:T):T {return x;} function unused():void {const f=id;} export function run(n:number):number {const f=id; return n;}";
    let mut program = crate::core_program::Program::new(unused);
    assert_eq!(program.number("run", 2.0), 2.0);
    let cast = "function double<T>(x:T) { return x*2; } export function run(n:number):number { return (double as (x:number)=>number)(n); }";
    let mut program = crate::core_program::Program::new(cast);
    assert_eq!(program.number("run", 3.0), 6.0);
    Ok(())
}

#[test]
fn function_arguments_check_declared_results_and_locate_escaping_values() -> anyhow::Result<()> {
    for (source, at, needle) in [
        (
            "export function run(): number { new PerformanceObserver(() => {}); return 1; }",
            "new PerformanceObserver(() => {})",
            "requires the runtime to call a guest function",
        ),
        (
            "export function run(): number { const it = [1].values(); it.map(x => x); return 1; }",
            "it.map(x => x)",
            "passing a callback to runtime 'map' requires the runtime to call a guest function",
        ),
        (
            "export function run(): number { process.nextTick(() => {}); return 1; }",
            "process.nextTick(() => {})",
            "process.nextTick is not supported",
        ),
        (
            "export function run(): number { process.on('exit', () => {}); return 1; }",
            "process.on('exit', () => {})",
            "passing a callback to runtime 'on' requires the runtime to call a guest function",
        ),
        (
            "export function run(): number { addEventListener('click', () => {}); return 1; }",
            "addEventListener('click', () => {})",
            "passing a callback to runtime 'addEventListener' requires the runtime to call a guest function",
        ),
    ] {
        let err = perry_wit::compile_core(source, "escape.ts").unwrap_err();
        let diagnostic = err.primary();
        assert_eq!(diagnostic.code(), codes::UNSUPPORTED_CONSTRUCT, "{err}");
        assert!(
            diagnostic.message().contains(needle),
            "expected '{needle}' in: {err}"
        );
        let span = diagnostic.span().context("diagnostic span")?;
        assert_eq!(&source[span.start_byte..span.end_byte], at, "{err}");
    }
    perry_wit::compile_core(
        "class Counter { value=1; nextTick(n:number) { return this.value+n; } }
         function sum(queueMicrotask:(n:number)=>number) { return queueMicrotask(2); }
         export function run():number { const process=new Counter(); return process.nextTick(sum(n=>n+1)); }",
        "shadow.ts",
    )?;
    let mut installed = crate::core_program::Program::new(
        "export function run(): number {
            const it = [2].values(), alias = it;
            alias.map = function (f) { return f(this.next().value); };
            return it.map(x => x + 1);
        }",
    );
    assert_eq!(installed.call("run", &[]).0[0].unwrap_f64(), 3.0);
    let array_callback = "function first(f:(n:number)=>number[][]) {return f(3)[0][0];}";
    let source = format!(
        "{array_callback} export function run() {{return first(n => [n].map(x => [x].map(y => y + 3)));}}"
    );
    let mut program = crate::core_program::Program::new(&source);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 6.0);
    let source = format!(
        "{array_callback} export function run() {{return first(n => n > 0 ? [[n]] : [n].map(x => [String(x)]));}}"
    );
    let err = perry_wit::compile_core(&source, "wrong-result.ts").unwrap_err();
    assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
    assert!(err.primary().message().contains("callback result"), "{err}");
    let wrong_alias = r#"
        function keep(x) { return x }
        function read(get: () => number[]) { return get()[0] }
        export function run() {
            const a = [], b = []
            a.push(1)
            b.push(2)
            const x = keep(a), y = keep(b)
            y.push("wrong")
            return read(() => x) + read(() => y)
        }"#;
    let err = perry_wit::compile_core(wrong_alias, "wrong-alias.ts").unwrap_err();
    assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
    assert!(err.primary().message().contains("callback result"), "{err}");
    let dynamic = r#"function apply(f:(n:number)=>number) {return f(1) + 1;}
        export function run():number {const v:any = JSON.parse('"s"'); return apply(x => v);}"#;
    let err = perry_wit::compile_core(dynamic, "boxed-result.ts").unwrap_err();
    assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
    let source = "function use(f:(n:number)=>number):number {return 1;} export function run():number {return use(2);}";
    let err = perry_wit::compile_core(source, "wrong.ts").unwrap_err();
    assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
    assert_eq!(
        err.primary()
            .span()
            .context("non-callable argument")?
            .start_byte,
        source.find("use(2)").unwrap(),
        "{err}"
    );
    for target in [
        "function target(x:string):string {return x;}",
        "function target<T>(x:T):T {return x;}",
    ] {
        let source = format!(
            "function apply(f:(n:number)=>string):number {{return 1;}} {target} export function run():number {{ return apply(target); }}"
        );
        let err = perry_wit::compile_core(&source, "type.ts").unwrap_err();
        assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
        assert_eq!(
            err.primary().span().context("argument use")?.start_byte,
            source.rfind("apply(target)").unwrap()
        );
    }
    for (record, code) in [
        ("{count:5}", codes::MISSING_REQUIRED_FIELD),
        ("{apply:1}", codes::TYPE_MISMATCH),
    ] {
        let source = format!(
            "type Op = {{apply:(x:string)=>string}};
             function make():Op {{ return {record}; }}
             export function run(input:string):string {{ return make().apply(input); }}"
        );
        let err = perry_wit::compile_core(&source, "callable-field.ts").unwrap_err();
        assert_eq!(err.primary().code(), code, "{err}");
        assert_eq!(
            err.primary().span().context("return location")?.start_byte,
            source.find("return").unwrap(),
            "{err}"
        );
    }
    Ok(())
}

#[test]
fn fresh_callback_results_preserve_discriminants() -> anyhow::Result<()> {
    let source = r#"
        type Span = { start:number, end:number };
        type Leaf = {kind:'Leaf', span:Span};
        type Filter = Leaf
            | {kind:'Call', name:string, args:Filter[], span:Span}
            | {kind:'Pipe', left:Filter, right:Filter, span:Span};
        type Wrap = (expr:Filter) => Filter;
        const tostringWrap: Wrap = (expr) => ({
            kind:'Pipe', left:expr,
            right:{kind:'Call', name:'tostring', args:[], span:expr.span},
            span:expr.span,
        });
        function invoke(wrap:Wrap, leaf:Leaf) {
            const result = wrap(leaf);
            if (result.kind !== 'Pipe' || result.right.kind !== 'Call') return -1;
            return result.right.name.length + result.left.span.end;
        }
        export function run(end:number):number {
            return invoke(tostringWrap, {kind:'Leaf', span:{start:0, end}});
        }"#;
    let mut program = crate::core_program::Program::new(source);
    assert_eq!(program.number("run", 3.0), 11.0);

    let invalid = r#"
        type Node = {kind:'End'} | {kind:'Link', next:Node};
        function ignore(wrap:(node:Node)=>Node) { return 1; }
        export function run():number { return ignore(node => ({kind:'Link', next:2})); }
    "#;
    let err = perry_wit::compile_core(invalid, "unused-callback.ts").unwrap_err();
    assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{err}");
    assert_eq!(
        err.primary().span().context("unused callback")?.start_byte,
        invalid.rfind("ignore(node").unwrap(),
        "{err}"
    );

    for body in [
        "return {kind:'Other', value:n};",
        "return {kind:'Ok'};",
        "if(n > 0) return {kind:'Ok', value:n};",
        "if(n > 0) return {kind:'Ok', value:n}; return {kind:'Ok', value:'bad'};",
        "const row = {kind:'Ok', value:n}; row.kind = 'Other'; return row;",
    ] {
        let source = format!(
            "type Row = {{kind:'Ok', value:number}};
             function consume(f:(n:number)=>Row) {{return 1;}}
             function make(n:number) {{ {body} }}
             export function run():number {{return consume(make);}}"
        );
        let err = perry_wit::compile_core(&source, "result.ts").unwrap_err();
        assert_eq!(err.primary().code(), codes::TYPE_MISMATCH, "{body}: {err}");
        assert_eq!(
            err.primary()
                .span()
                .context("callback argument")?
                .start_byte,
            source.rfind("consume(make)").unwrap(),
            "{body}: {err}"
        );
    }
    Ok(())
}

#[test]
fn callback_contracts_keep_runtime_builtin_observations() {
    let source = r#"
        function ignore(cb:(s:string|null)=>number) { return 1; }
        function unused(s) { return Number(JSON.parse('[]').filter.name.length); }
        function invoke(f:(s:string|null)=>number, label:string) { return f(label); }
        function read(s) { return Number(JSON.parse('[]').map.name.length) + (s === null ? 2 : 1); }
        export function run():number {
            ignore(unused);
            return invoke(read, 'hi') + ('filter' in JSON.parse('[]') ? 100 : 0);
        }
        export function wildcard(code:number):number {
            const key = String.fromCodePoint(code) + 'ilter';
            return typeof JSON.parse('[]')[key] === 'function' ? 1 : 0;
        }"#;
    let mut program = crate::core_program::Program::new(source);
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 104.0);
    assert_eq!(program.number("wildcard", 102.0), 1.0);
}

#[test]
fn unresolved_parameter_patterns_keep_the_source_location() -> anyhow::Result<()> {
    for pattern in ["{ w, h }", "[first]"] {
        let source = format!("export function probe(n:number, {pattern}) {{ return n; }}");
        let error = perry_wit::compile_core(&source, "pattern.ts")
            .err()
            .context("expected an unannotated parameter pattern")?;
        let diagnostic = error.primary();
        assert_eq!(diagnostic.code(), codes::MISSING_TYPE_ANNOTATION, "{error}");
        let span = diagnostic.span().context("parameter pattern span")?;
        assert_eq!(source.get(span.start_byte..span.end_byte), Some(pattern));
        assert!(
            diagnostic
                .notes()
                .iter()
                .any(|note| note.message() == "in parameter 2 of 'probe'"),
            "{error}"
        );
        assert!(!error.to_string().contains("__"), "{error}");
    }
    Ok(())
}

#[test]
fn values_outside_an_annotation_widen_their_slot() -> anyhow::Result<()> {
    use crate::node_oracle::assert_numbers;
    for (source, expected) in [
        (
            r#"
        class Holder {
            #row: number[] = [1]
            append() { this.#row.push("wrong"); return this.#row }
        }
        export function run(): number { return new Holder().append()[1] === "wrong" ? 1 : 0 }"#,
            1.0,
        ),
        (
            r#"
        export function run(): number {
            const xs: number[] = [1]
            const rows: Array<[number[], string]> = []
            rows.push([xs, "x"])
            const wider: (number | undefined)[] = rows[0][0]
            wider[0] = undefined
            xs.push("wrong")
            return xs[0] === undefined && xs[1] === "wrong" ? xs.length : 0
        }"#,
            2.0,
        ),
        (
            r#"
        export function run(): number {
            const box: {value:unknown} = {value:{xs:[1]}}
            const typed = box.value as {xs:number[]}
            const saved:any = box.value
            saved.xs[0] = undefined
            typed.xs.push("wrong")
            return saved.xs[1] === "wrong" ? typed.xs.length : 0
        }"#,
            2.0,
        ),
        (
            "export function run():number { let x; x=1; for (let i=0; i<3; i++) x=[x]; return JSON.stringify(x)==='[[[1]]]' ? 1 : 0; }",
            1.0,
        ),
        (
            "function wrap(n) { return n === 0 ? 0 : [wrap(n - 1)]; } export function run():number { return JSON.stringify(wrap(2))==='[[0]]' ? 1 : 0; }",
            1.0,
        ),
        (
            "export function run():number { const numbers:number[]=[1]; const names:string[]=['a']; const either:number[] | string[] = numbers.length > 0 ? names : numbers; names.push('b'); return either===names && [1].concat(...[numbers, numbers]).length===3 ? either.length : 0; }",
            2.0,
        ),
        (
            "interface Pair { a:number; b:number } function check(a:number, b:number):number { return a+b; } export function run():number { const pair:Pair={a:1, b:'x'}; return check(pair.a, pair.b)==='1x' ? 1 : 0; }",
            1.0,
        ),
        (
            "interface Vector { x:number; y:number } type X=Pick<Vector,'x'>; export function run():number { const v:X & Partial<Vector>={y:4}; return v.x===undefined ? v.y : 0; }",
            4.0,
        ),
        (
            "interface Item { value:number|null } export function run():number { const item:Item={}; return item.value===undefined ? 1 : 0; }",
            1.0,
        ),
        (
            "function build():Map<string,string> { const base=JSON.parse('{\"y\":\"v\"}'); return {x: base.y}; } export function run():number { return JSON.stringify(build())==='{\"x\":\"v\"}' ? 1 : 0; }",
            1.0,
        ),
        (
            "export function run():number { new Promise<()=>number>(resolve => resolve(() => 'wrong')); new Promise<number>(resolve => resolve(Promise.resolve('wrong'))); return 1; }",
            1.0,
        ),
        (
            "function wrap<T>(value:T):number { return value; } class Box<T> { value:T; constructor(value:T) { this.value=value; } asNumber():number { return this.value; } } export function run():number { return wrap('bad')==='bad' && new Box('bad').asNumber()==='bad' ? 1 : 0; }",
            1.0,
        ),
        (
            "function size<T>(value:T):number { return value.length; } export function run():number { return ['abc'].map((v, i, group:(string|null)[]) => size(group[0]))[0]; }",
            3.0,
        ),
        (
            "export function run():number { const pair:[number,string]=[1,'a']; return pair.pop()==='a' ? pair.length : 0; }",
            1.0,
        ),
    ] {
        assert_numbers(source, &[("run", &[], expected)])?;
    }
    let shapes = r#"type Shape = { tag: "a"; val: number } | { tag: "b"; val: string };"#;
    for writer in ["flip", "flag ? flip : (): void => {}", "() => flip()"] {
        let source = format!(
            r#"{shapes}
export function run(n: number): number {{
  const flag = n === 1;
  let local: Shape = {{ tag: "a", val: 1 }};
  const flip = (): void => {{ local = {{ tag: "b", val: "x" }}; }};
  const writer = {writer};
  let total = 0;
  if (local.tag === "a") {{
    for (let i = 0; i < 2; i++) {{ total += local.val; writer(); }}
  }}
  return total === "1x" ? 1 : 0;
}}"#
        );
        assert_numbers(&source, &[("run", &[1.0], 1.0)])?;
    }
    for (call, expected) in [("count(1)", 0.0), ("flip()", 1.0), ("invoke(flip)", 1.0)] {
        let source = format!(
            r#"{shapes}
let current: Shape = {{ tag: "a", val: 1 }};
function count(n: number): number {{ return n > 0 ? count(n - 1) : 0; }}
function invoke(f: () => void): void {{ f(); }}
function flip(): void {{ current = {{ tag: "b", val: "x" }}; }}
export function run(): number {{
  switch (current.tag) {{
    case "a": {call}; return current.val === "x" ? 1 : 0;
    default: return current.val.length;
  }}
}}"#
        );
        assert_numbers(&source, &[("run", &[], expected)])?;
    }
    Ok(())
}

#[test]
fn generic_specialization_budget_is_per_function() -> anyhow::Result<()> {
    use anyhow::Context;
    use std::fmt::Write;
    let mut source = String::new();
    for id in 0..257 {
        writeln!(
            source,
            "function id{id}<T>(value: T): T {{ return value; }}"
        )?;
    }
    source.push_str("export function run(): number { let total = 0; ");
    for id in 0..257 {
        writeln!(source, "total += id{id}(1);")?;
    }
    source.push_str("return total; }");
    api::compile_core(&program_with("budget.ts", &source, &[]))?;

    let repeated = "{ const fs = [inc]; total += count(fs,fs) + ({size,fs}).size(); }".repeat(257);
    let source = format!(
        "function inc(n) {{return n+1;}} function count(a,b) {{return a.length + b.length;}}
         function size() {{return this.fs.length;}}
         export function run():number {{let total=0; {repeated} return total;}}"
    );
    api::compile_core(&program_with("callable-arrays.ts", &source, &[]))?;

    // The first recursive call changes the key; the second reuses it.
    api::compile_core(&program_with(
        "finite.ts",
        "function again<T>(value:T, n:number):number { return n<=0 ? 0 : again([0], n-1); }
         function len(xs) { return xs.length === 0 ? 0 : 1 + len(xs.slice(1)); }
         export function run():number {return again(0, 2) + len([1, 2, 3]) + len('abcd');}",
        &[],
    ))?;
    let mut finite = String::from(
        "function count<T>(v:T):number {return 1;} function inc(n){return n+1;}
         export function run():number {let n=0;",
    );
    for id in 0..255 {
        writeln!(finite, "n += count({{field{id}: 1}});")?;
    }
    // Both alias patterns share the 256th body. Only a new logical shape exceeds the budget.
    finite.push_str("const a=[inc], b=[inc]; n += count({x:a,y:a}) + count({x:a,y:b});");
    let at_limit = format!("{finite} return n;}}");
    api::compile_core(&program_with("alias-patterns.ts", &at_limit, &[]))?;
    finite.push_str("return n + count({field255: 1});}");
    let ignored = finite.replace("count<T>(v:T)", "count(v)");
    api::compile_core(&program_with("unused-parameter.ts", &ignored, &[]))?;
    let forwarded = ignored.replace(
        "function count(v):number {return 1;}",
        "function consume(v:unknown):number {return 1;}
         function count(v):number {return consume(v);}",
    );
    api::compile_core(&program_with("dynamic-parameter.ts", &forwarded, &[]))?;
    for (source, function, grows) in [
        (finite.as_str(), "count", false),
        (
            "function grow<T>(value:T):number {return grow([value]);} export function run():number {return grow(1);}",
            "grow",
            true,
        ),
        (
            "function grow<T,F>(f:F,x:T):number { return grow(f,[x]); } function inc(n:number):number {return n+1;} export function run():number { return grow(inc,1); }",
            "grow",
            true,
        ),
    ] {
        let error = api::compile_core(&program_with("budget.ts", source, &[]))
            .err()
            .context("expected the per-function specialization budget to be exhausted")?;
        assert_eq!(error.primary().code(), codes::UNSUPPORTED_CONSTRUCT);
        let expected = if grows {
            format!("each recursive call of {function} nests the previous type of argument T")
        } else {
            format!("256 distinct argument lists reached for {function}")
        };
        assert!(error.to_string().contains(&expected), "{error}");
    }
    Ok(())
}

#[test]
fn generic_property_reads_require_a_live_argument_guard() -> anyhow::Result<()> {
    use anyhow::Context;
    for body in [
        "return size(message);",
        "return size('ok', message.length);",
        "if (message !== null) { message = null; return size(message); } return 0;",
        "if (message === null) { return 0; } else { message = null; } return size(message);",
        "const reset = (): void => { message = null; }; if (message !== null) { reset(); return size(message); } return 0;",
        "if (message === null) return 0; new Promise(r => { message = null; r(1); }); return size(message);",
        "if (message === null) return 0; [1].forEach(() => { message = null; }); return size(message);",
        r#"
          const later = async () => {
            if (message === null) return 0;
            await new Promise(resolve => setTimeout(resolve, 1));
            return size(message);
          };
          later();
          message = null;
          return 0;
        "#,
        "if (message !== undefined) return size(message); return 0;",
        "return [message].map(v => { if (v === null) return 0; v = null; return size(v); })[0];",
    ] {
        let source = format!(
            "function size<T>(value:T):number {{return value.length;}} export function run(message:string|null):number {{ {body} }}"
        );
        let error = api::compile_core(&program_with("guard.ts", &source, &[]))
            .err()
            .with_context(|| format!("expected a nullable-property error for {body}"))?;
        assert_eq!(
            error.primary().code(),
            codes::POSSIBLY_NULL_RECEIVER,
            "{body}: {error}"
        );
    }
    Ok(())
}

/// MIR narrowing diagnostics reach the API with the span of the unproven read; the accepted
/// and rejected control flow is covered by the frontend's tests.

#[test]
fn deferred_local_reports_incompatible_native_writes_at_its_declaration() -> anyhow::Result<()> {
    let source = r#"export function run(flag: boolean): boolean {
  const regex = /[a]/g;
  let storage;
  if (flag) storage = regex;
  else storage = { marker: 1 };
  return storage === regex;
}"#;
    let error = perry_wit::compile_core(source, "storage.ts")
        .err()
        .context("expected unsupported storage")?;
    let diagnostic = error.primary();
    assert_eq!(diagnostic.code(), codes::UNSUPPORTED_TYPE, "{error}");
    assert!(diagnostic.message().contains("local 'storage'"), "{error}");
    let span = diagnostic.span().context("missing binding location")?;
    assert_eq!((span.start_line, span.start_column), (3, 7));
    assert_eq!(source.get(span.start_byte..span.end_byte), Some("storage"));
    Ok(())
}

#[test]
fn inference_engine_diagnostics_strip_internal_names_and_bound_recursion() -> anyhow::Result<()> {
    for call in [
        "Object.keys(host)",
        "new Uint8Array(host)",
        "JSON.stringify({host})",
    ] {
        let source = format!(
            "import host from 'node:dgram';\nexport function run():number {{ {call}; return 0; }}"
        );
        let err = perry_wit::compile_core(&source, "host.ts")
            .expect_err("the opaque host module cannot be used as a value");
        assert_eq!(err.primary().code(), codes::UNSUPPORTED_CONSTRUCT, "{err}");
        let span = err.primary().span().context("host module use")?;
        assert_eq!(span.file.to_string_lossy(), "host.ts", "{err}");
    }

    // Polymorphic recursion hits the explicit specialization budget instead of diverging.
    let poly = perry_wit::compile_core(
        "function wrap(x, n) { return n <= 0 ? x : wrap([x], n - 1); }\nexport function run(): number { wrap(1, 3); return 0; }\n",
        "poly.js",
    )
    .err()
    .context("expected specialization limit diagnostic")?;
    assert_eq!(poly.primary().code(), codes::UNSUPPORTED_CONSTRUCT);
    assert!(
        poly.primary()
            .message()
            .contains("each recursive call of wrap nests the previous type"),
        "{poly}"
    );

    let nested = format!("{}1{}", "[".repeat(17), "]".repeat(17));
    api::compile_core(&program_with(
        "nested-literal.ts",
        &format!("export function run():string {{ return JSON.stringify({nested}); }}"),
        &[],
    ))?;

    // Self-nesting composites (empty arrays, recursive unions, and loops) widen cleanly and explain why.
    for (source, file, expected_code) in [
        (
            "export function run(): number { const a = []; a.push(a); return a.length; }\n",
            "self_nest_array.js",
            codes::MISSING_TYPE_ANNOTATION,
        ),
        (
            "function tree(n) { return n === 0 ? null : { next: tree(n - 1) }; }\nexport function run(): number { return JSON.stringify(tree(2)).length; }\n",
            "self_nest_record.js",
            codes::MISSING_TYPE_ANNOTATION,
        ),
    ] {
        let self_nest = perry_wit::compile_core(source, file)
            .err()
            .context("expected widening diagnostic")?;
        assert_eq!(self_nest.primary().code(), expected_code, "{self_nest}");
        assert!(
            self_nest.to_string().contains("nests itself"),
            "expected self-nesting explanation in diagnostic: {self_nest}"
        );
    }
    Ok(())
}
