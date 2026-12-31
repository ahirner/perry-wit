use super::{WorldFunction, names::to_camel_case, world_functions};
use std::collections::HashMap;
use wit_parser::{Resolve, World, WorldItem, WorldKey};

pub struct Implementation<'r> {
    pub entry: WorldFunction<'r>,
    pub name: Box<str>,
}

/// Qualify only ambiguous interface prefixes, using the original candidates for
/// every decision. A qualified name can still collide with a direct export.
pub fn implementations<'r>(resolve: &'r Resolve, world: &'r World) -> Vec<Implementation<'r>> {
    let count = world
        .exports
        .values()
        .map(|item| match item {
            WorldItem::Interface { id, .. } => resolve.interfaces[*id].functions.len(),
            WorldItem::Function(_) => 1,
            WorldItem::Type { .. } => 0,
        })
        .sum();
    let mut items = Vec::with_capacity(count);
    for entry in world_functions(resolve, world.exports.iter()) {
        let name = if entry.interface.is_some() {
            let interface = match entry.key {
                WorldKey::Name(name) => name.as_str(),
                WorldKey::Interface(id) => resolve.interfaces[*id]
                    .name
                    .as_deref()
                    .unwrap_or("interface"),
            };
            to_camel_case(&format!("{interface}-{}", entry.function.name))
        } else {
            to_camel_case(&entry.function.name)
        };
        items.push(Implementation {
            entry,
            name: name.into_boxed_str(),
        });
    }
    let mut frequencies = HashMap::with_capacity(items.len());
    for item in &items {
        *frequencies.entry(item.name.as_ref()).or_insert(0usize) += 1;
    }
    let qualify: Vec<_> = items
        .iter()
        .enumerate()
        .filter_map(|(i, item)| {
            (item.entry.interface.is_some() && frequencies[item.name.as_ref()] > 1).then_some(i)
        })
        .collect();
    drop(frequencies);
    for i in qualify {
        items[i].name = to_camel_case(&items[i].entry.core_name()).into_boxed_str();
    }
    items
}

/// Namespace members and resource methods do not claim a top-level function.
#[derive(Default)]
pub struct ClaimedNames<'a>(HashMap<&'a str, &'a Implementation<'a>>);

impl<'a> ClaimedNames<'a> {
    pub fn validate(items: &'a [Implementation<'a>]) -> Result<(), ImplementationNameCollision> {
        let mut claimed = ClaimedNames(HashMap::with_capacity(items.len()));
        items.iter().try_for_each(|item| claimed.claim(item))
    }

    pub fn claim(
        &mut self,
        item: &'a Implementation<'a>,
    ) -> Result<(), ImplementationNameCollision> {
        if let Some(first) = self.0.insert(&item.name, item) {
            return Err(ImplementationNameCollision {
                first: first.entry.core_name(),
                second: item.entry.core_name(),
                implementation: item.name.to_string(),
            });
        }
        Ok(())
    }
}

#[derive(Debug, thiserror::Error)]
#[error(
    "WIT exports '{first}' and '{second}' both require TypeScript implementation '{implementation}'"
)]
pub struct ImplementationNameCollision {
    first: String,
    second: String,
    implementation: String,
}
