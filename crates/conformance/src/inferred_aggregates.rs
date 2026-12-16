use crate::{
    emit::Emitter,
    registry::{Case, Contract},
};
use proptest::prelude::*;
use serde::{Deserialize, Serialize};

const REQUIRES_ELEMENT_TYPE: &str = "an empty array literal needs a declared element type";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Element {
    Number,
    Text,
    Boolean,
    Record,
    Array,
}

impl Element {
    fn ty(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::Text => "string",
            Self::Boolean => "boolean",
            Self::Record => "{id:number,name:string,tags:string[],nested:{x:number,y:number}}",
            Self::Array => "number[]",
        }
    }

    fn value(self, n: &str) -> String {
        let marked = format!("mark(trace,{n})");
        match self {
            Self::Number => marked,
            Self::Text => format!("'é_' + {marked}"),
            Self::Boolean => format!("({marked} > 0)"),
            Self::Record => format!(
                "{{id:{marked},name:'item_'+({n}),tags:['a_'+({n}),'b_'+({n})],nested:{{x:{n},y:-({n})}}}}"
            ),
            Self::Array => format!("[{marked},({n})+1]"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Storage {
    #[default]
    Array,
    Dictionary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Form {
    Annotated,
    Aliased,
    Branches,
    Loop,
    Temporaries,
    Helper,
    AppendIndex,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Write {
    value: i16,
    index: Option<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub struct AggregateCase {
    #[serde(default)]
    storage: Storage,
    element: Element,
    seed: i16,
    writes: Vec<Write>,
    aliases: u8,
    form: Form,
    #[serde(default)]
    dynamic_write: Option<DynamicWrite>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum DynamicWrite {
    Push,
    Index,
    Conditional,
}

impl AggregateCase {
    pub(crate) fn variants(&self) -> impl Iterator<Item = Self> + '_ {
        [
            Form::Aliased,
            Form::Branches,
            Form::Loop,
            Form::Temporaries,
            Form::Helper,
            Form::AppendIndex,
        ]
        .into_iter()
        .filter(|_| self.form == Form::Annotated)
        .map(|form| Self {
            form,
            ..self.clone()
        })
    }

    pub(crate) fn source(&self) -> String {
        self.emit(self.form, self.dynamic_write)
    }

    fn emit(&self, form: Form, dynamic: Option<DynamicWrite>) -> String {
        let mut e = Emitter::default();
        e.line(format_args!(
            "function mark(trace:number[],n:number):number {{trace.push(n);return n;}}"
        ));
        e.line(format_args!(
            "function observe(trace:number[],text:string|undefined):void {{const bytes=new TextEncoder().encode(text);trace.push(-999,bytes.length);for(let i=0;i<bytes.length;i++){{const byte=bytes[i];if(byte===undefined)throw 91;trace.push(byte);}}}}"
        ));
        e.block(
            format_args!("export function run(x:number):{{value:number,trace:number[]}}"),
            |e| {
                e.line(format_args!("const trace:number[]=[];"));
                let ty = if form == Form::Annotated && dynamic.is_none() {
                    self.element.ty()
                } else {
                    "any"
                };
                match self.storage {
                    Storage::Array => e.line(format_args!("const values:({ty})[]=[];")),
                    Storage::Dictionary => {
                        let ty = if form == Form::Annotated { format!("Record<string,{ty}>") } else { "any".into() };
                        e.line(format_args!("const values:{ty}={{}};"));
                    }
                }
                for i in 0..self.aliases {
                    let source = if i == 0 {
                        "values".into()
                    } else {
                        format!("alias{}", i - 1)
                    };
                    e.line(format_args!("const alias{i}={source};"));
                }
                let mut len = 0;
                let seed = Write {
                    value: self.seed,
                    index: None,
                };
                let mut statements = Vec::new();
                for (step, write) in std::iter::once(&seed).chain(&self.writes).enumerate() {
                    let index = write
                        .index
                        .map(|index| usize::from(index) % len);
                    let value = if form == Form::Helper {
                        format!("make(trace,{})", write.value)
                    } else {
                        self.element.value(&write.value.to_string())
                    };
                    let receiver = if form == Form::Annotated
                        || step % (usize::from(self.aliases) + 1) == 0
                    {
                        "values".into()
                    } else {
                        format!("alias{}", (step - 1) % usize::from(self.aliases))
                    };
                    let assignment = |receiver: &str, value: &str| match (self.storage, index) {
                        (Storage::Dictionary, index) => format!("{receiver}['field_'+{}]={value};", index.unwrap_or(len)),
                        (Storage::Array, Some(index)) => format!("{receiver}[{index}]={value};"),
                        (Storage::Array, None) if form == Form::AppendIndex => format!("{receiver}[{receiver}.length]={value};"),
                        (Storage::Array, None) => format!("{receiver}.push({value});"),
                    };
                    let statement = match form {
                        Form::Temporaries => format!(
                            "const item{step}={value};{}",
                            assignment(&receiver, &format!("item{step}"))
                        ),
                        Form::Branches => format!(
                            "if(x<0){{{}}}else{{{}}}",
                            assignment("values", &value),
                            assignment(&receiver, &value)
                        ),
                        _ => assignment(&receiver, &value),
                    };
                    statements.push(statement);
                    if index.is_none() {
                        len += 1;
                    }
                }
                if let Some(dynamic) = dynamic {
                    let receiver = if self.aliases == 0 {
                        "values".into()
                    } else {
                        format!("alias{}", self.aliases - 1)
                    };
                    let bad = "JSON.parse('{\"incompatible\":true}')";
                    let value = match dynamic {
                        DynamicWrite::Push | DynamicWrite::Index => bad.into(),
                        DynamicWrite::Conditional => format!(
                            "x<0?{}:{bad}",
                            self.element.value(&self.seed.to_string())
                        ),
                    };
                    let (prefix, value) = if form == Form::Temporaries {
                        (format!("const incompatible={value};"), "incompatible".into())
                    } else {
                        (String::new(), value)
                    };
                    let statement = match (self.storage, dynamic) {
                        (Storage::Dictionary, _) => format!("{prefix}{receiver}['field_0']={value};"),
                        (Storage::Array, DynamicWrite::Push | DynamicWrite::Conditional) => format!("{prefix}{receiver}.push({value});"),
                        (Storage::Array, DynamicWrite::Index) => format!("{prefix}{receiver}[0]={value};"),
                    };
                    statements.push(statement);
                }
                if form == Form::Loop {
                    e.block(
                        format_args!("for(let step=0;step<{};step++)", statements.len()),
                        |e| {
                            e.block(format_args!("switch(step)"), |e| {
                                for (i, statement) in statements.iter().enumerate() {
                                    e.line(format_args!("case {i}: {statement} break;"));
                                }
                            });
                        },
                    );
                } else {
                    for statement in statements {
                        e.line(format_args!("{statement}"));
                    }
                }
                let alias = if self.aliases == 0 {
                    "values".into()
                } else {
                    format!("alias{}", self.aliases - 1)
                };
                let length = match self.storage {
                    Storage::Array => "values.length",
                    Storage::Dictionary => "Object.keys(values).length",
                };
                e.line(format_args!(
                    "observe(trace,JSON.stringify(values));observe(trace,JSON.stringify({alias}));trace.push({length});"
                ));
                e.line(format_args!("return {{value:x,trace}};"));
            },
        );
        if form == Form::Helper {
            e.line(format_args!("function make(trace:number[],n:number) {{const item=forward(trace,n);return item;}}"));
            e.line(format_args!(
                "function produce(trace:number[],n:number) {{return {};}}",
                self.element.value("n")
            ));
            e.line(format_args!(
                "function forward(trace:number[],n:number) {{return produce(trace,n);}}"
            ));
        }
        e.finish()
    }
}

fn strategy(storage: Storage) -> BoxedStrategy<Case> {
    (
        prop_oneof![
            Just(Element::Number),
            Just(Element::Text),
            Just(Element::Boolean),
            Just(Element::Record),
            Just(Element::Array)
        ],
        -20i16..=20,
        prop::collection::vec((-20i16..=20, prop::option::of(any::<u8>())), 0..=6),
        1..=4u8,
        prop::option::of(prop_oneof![
            Just(DynamicWrite::Push),
            Just(DynamicWrite::Index),
            Just(DynamicWrite::Conditional)
        ]),
    )
        .prop_map(move |(element, seed, writes, aliases, dynamic_write)| {
            Case::InferredAggregate(AggregateCase {
                storage,
                element,
                seed,
                aliases,
                form: Form::Annotated,
                dynamic_write,
                writes: writes
                    .into_iter()
                    .map(|(value, index)| Write { value, index })
                    .collect(),
            })
        })
        .boxed()
}

pub(crate) fn contract() -> Contract {
    let mut witnesses: Vec<(&'static str, Case)> = vec![
        (
            "uniform-records-and-aliases",
            Case::command(include_str!("../cases/inferred_arrays.ts")),
        ),
        (
            "dependent-arrays",
            Case::command(
                "const a:any[]=[];a.push(1);const b:any[]=[];b.push(a[0]);const c:any[]=[];c.push(b[0]+a.length);console.log(JSON.stringify(c));",
            ),
        ),
    ];
    for (partition, source) in [
        (
            "mixed-index-writes",
            "const a:any[]=[];for(let i=0;i<4;i++)a.push(i);a[0]={value:7};a[1]='payload';console.log(JSON.stringify(a));",
        ),
        (
            "mixed-alias",
            "const a:any[]=[];const alias=a;a.push(1);alias.push('text');console.log(JSON.stringify(a),JSON.stringify(alias));",
        ),
        (
            "mixed-branch",
            "function run(flag:boolean):void{const a:any[]=[];if(flag)a.push(1);else a.push('text');console.log(JSON.stringify(a));}run(true);run(false);",
        ),
        (
            "returned-alias",
            "function make():number[]{const a:any[]=[];a.push(1);return a;}console.log(make().length);",
        ),
        (
            "mixed-function-write",
            "const a:any[]=[];a.push(1);function mutate():void{a.push('text');}mutate();console.log(JSON.stringify(a));",
        ),
        (
            "reassigned-alias",
            "const a:any[]=[];let alias=a;a.push('s');alias=[2];alias.push(3);console.log(JSON.stringify(a),JSON.stringify(alias));",
        ),
        (
            "conflicting-conditional-field",
            "function run(flag:boolean){const a:any[]=[];a.push({value:flag?1:'bad'});console.log(JSON.stringify(a));}run(true);run(false);",
        ),
        (
            "conflicting-nested-array",
            "const a:any[]=[];a.push({values:[1,'bad']});console.log(JSON.stringify(a));",
        ),
        // An array that no element reaches holds nothing.
        ("no-writes", "const a:any[]=[];console.log(a.length);"),
        // Serialization reads the array as a dynamic value, which gives it dynamic storage.
        (
            "no-writes-serialized",
            "const a:any[]=[];console.log(JSON.stringify(a));",
        ),
        (
            "string-key-write",
            "const a:any[]=[];a.push(1);a['k' as any]=2;const alias=a;console.log(a[0],alias['k' as any],a.length,Object.keys(a).join(),JSON.stringify(alias));",
        ),
    ] {
        witnesses.push((partition, Case::command(source)));
    }
    for (partition, source) in [
        (
            "unknown-call",
            "function mutate(a:number[]):void{a.push(2);}const a:any[]=[];a.push(1);mutate(a);",
        ),
        (
            "closure-capture",
            "const a:any[]=[];a.push(1);const mutate=()=>{a.push('bad');};mutate();",
        ),
        (
            "reassigned-typed-alias",
            "const a:any[]=[];let alias=a;a.push(1);const other:string[]=['s'];alias=other;alias.push(2);",
        ),
        (
            "stored-alias",
            "const a:any[]=[];a.push(1);const holder={items:a};holder.items.push('bad');",
        ),
    ] {
        let diagnostic = if partition == "reassigned-typed-alias" {
            "differs from the expected type"
        } else {
            REQUIRES_ELEMENT_TYPE
        };
        witnesses.push((partition, Case::reject(source, diagnostic)));
    }

    witnesses.push((
        "mutable-element-alias",
        Case::command("const a:any[]=[];a.push({tags:['ok']});const tags=a[0].tags;a[0].tags.push(1);console.log(JSON.stringify(a),JSON.stringify(tags));"),
    ));
    witnesses.push((
        "conditional-temporary",
        Case::InferredAggregate(AggregateCase {
            storage: Storage::Array,
            element: Element::Number,
            seed: 0,
            writes: vec![],
            aliases: 1,
            form: Form::Annotated,
            dynamic_write: Some(DynamicWrite::Conditional),
        }),
    ));

    witnesses.extend(uniform_witnesses(Storage::Array));
    Contract::equivalence(
        "ecma.array.inferred_storage",
        witnesses,
        strategy(Storage::Array),
    )
}

pub(crate) fn dictionary_contract() -> Contract {
    let mut witnesses: Vec<(&'static str, Case)> = vec![(
        "computed-keys-and-json-residue",
        Case::command(include_str!("../cases/inferred_dictionaries.ts")),
    )];
    for (partition, source) in [
        (
            "conflicting-alias",
            "const d:any={};const alias=d;d['field_'+1]=1;alias['field_'+2]='bad';console.log(JSON.stringify(d),JSON.stringify(alias));",
        ),
        (
            "conflicting-branch",
            "function run(flag:boolean){const d:any={};if(flag)d['field_'+1]=1;else d['field_'+1]='bad';console.log(JSON.stringify(d));}run(true);run(false);",
        ),
        (
            "numeric-key",
            "const d:any={};d['field_'+1]=1;d[2]=3;console.log(JSON.stringify(d));",
        ),
        (
            "reassigned-alias",
            "const d:any={};let alias=d;d['field_'+1]=1;alias={};alias['field_'+1]=2;console.log(JSON.stringify(d),JSON.stringify(alias));",
        ),
        (
            "returned-alias",
            "function make(){const d:any={};d['field_'+1]=1;return d;}console.log(JSON.stringify(make()));",
        ),
        (
            "open-json-source",
            "const d:any=JSON.parse('{}');d['field_'+1]=1;console.log(JSON.stringify(d));",
        ),
        (
            "unknown-call",
            "function mutate(d:Record<string,number>){d.x=2;return d;}const d:any={};d['field_'+1]=1;const changed=mutate(d);console.log(changed===d,d.x,JSON.stringify(d));",
        ),
        (
            "stored-alias",
            "const d:any={};d['field_'+1]=1;const holder={d};holder.d.x='bad';console.log(holder.d===d,d.x,JSON.stringify(d));",
        ),
        (
            "mutable-element-alias",
            "const d:any={};d['field_'+1]={tags:['ok']};const tags=d['field_'+1].tags;d['field_'+1].tags.push(1);console.log(JSON.stringify(d),JSON.stringify(tags));",
        ),
    ] {
        witnesses.push((partition, Case::command(source)));
    }
    witnesses.push((
        "declared-value-type",
        Case::reject(
            "const d:Record<string,number>={};d['field_'+1]='bad';",
            "differs from the expected type",
        ),
    ));
    witnesses.extend(uniform_witnesses(Storage::Dictionary));
    Contract::equivalence(
        "ecma.object.inferred_storage",
        witnesses,
        strategy(Storage::Dictionary),
    )
}

fn uniform_witnesses(storage: Storage) -> impl Iterator<Item = (&'static str, Case)> {
    [
        ("number-writes", Element::Number),
        ("string-writes", Element::Text),
        ("boolean-writes", Element::Boolean),
        ("record-writes", Element::Record),
        ("nested-array-writes", Element::Array),
    ]
    .into_iter()
    .map(move |(partition, element)| {
        (
            partition,
            Case::InferredAggregate(AggregateCase {
                storage,
                element,
                seed: 0,
                aliases: 3,
                dynamic_write: None,
                form: Form::Annotated,
                writes: vec![
                    Write {
                        value: 1,
                        index: None,
                    },
                    Write {
                        value: -2,
                        index: Some(0),
                    },
                    Write {
                        value: 3,
                        index: Some(1),
                    },
                ],
            }),
        )
    })
}
