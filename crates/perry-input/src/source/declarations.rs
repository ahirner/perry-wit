use perry_hir::{
    ir::{Interface, TypeAlias},
    types::Type,
};
use std::collections::HashMap;

enum Definition<'h> {
    Interface(&'h Interface),
    Alias(&'h Type),
}

pub(crate) struct Names<'h>(HashMap<&'h str, Definition<'h>>);

impl<'h> Names<'h> {
    pub(crate) fn new(interfaces: &'h [Interface], aliases: &'h [TypeAlias]) -> Self {
        Self(
            interfaces
                .iter()
                .map(|d| (d.name.as_str(), Definition::Interface(d)))
                .chain(
                    aliases
                        .iter()
                        .map(|d| (d.name.as_str(), Definition::Alias(&d.ty))),
                )
                .collect(),
        )
    }

    pub(crate) fn field(&self, receiver: &str, key: &str) -> Option<&'h Type> {
        let mut pending = vec![receiver];
        let mut seen = std::collections::HashSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name) {
                continue;
            }
            if seen.len() > 32 {
                return None;
            }
            match self.0.get(name)? {
                Definition::Interface(d) => {
                    if let Some(p) = d.properties.iter().find(|f| f.name == key) {
                        return Some(&p.ty);
                    }
                    for parent in d.extends.iter().rev() {
                        if let Type::Named(n) = parent {
                            pending.push(n)
                        }
                    }
                }
                Definition::Alias(Type::Named(n)) => pending.push(n),
                Definition::Alias(Type::Object(o)) => return o.properties.get(key).map(|p| &p.ty),
                _ => return None,
            }
        }
        None
    }
}

#[test]
fn unproductive_alias_expansion_is_bounded() -> std::result::Result<(), Box<dyn std::error::Error>>
{
    let mut source =
        String::from("type Cycle = Cycle; type Fields = {a:number}; interface Base { a:number }");
    for index in 0..64 {
        let next = if index == 63 {
            "Fields".into()
        } else {
            format!("Chain{}", index + 1)
        };
        let parent = if index == 0 {
            "Base".into()
        } else {
            format!("Parent{}", index - 1)
        };
        source.push_str(&format!(
            "type Chain{index} = {next}; interface Parent{index} extends {parent} {{}}"
        ));
    }
    let ast = crate::source::parse(&source, "resolution.ts")?;
    let module = perry_hir::lower_module(&ast, "main", "resolution.ts")?;
    let names = Names::new(&module.interfaces, &module.type_aliases);
    let field = |name: &str| names.field(name, "a");
    assert!(field("Fields").is_some());
    assert!(field("Parent0").is_some());
    for name in ["Cycle", "Chain0"] {
        assert!(field(name).is_none(), "{name}");
    }
    // Warm the parents in order; a deep query has the same limit with a warm cache.
    for index in 0..64 {
        let field = field(&format!("Parent{index}"));
        if index == 63 {
            assert!(field.is_none());
        }
    }
    Ok(())
}
