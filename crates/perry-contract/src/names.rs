//! Declaration identities, reachable WIT types and their TypeScript names.
use std::collections::HashSet;
use wit_parser::{LiveTypes, Resolve, Type, TypeDefKind, TypeId, TypeOwner, World};

/// Converts a kebab-case or snake_case string into camelCase.
pub fn to_camel_case(s: &str) -> String {
    let mut result = String::with_capacity(s.len());
    let mut capitalize_next = false;
    for (i, c) in s.chars().enumerate() {
        if !c.is_ascii_alphanumeric() {
            capitalize_next = true;
        } else if capitalize_next {
            result.push(c.to_ascii_uppercase());
            capitalize_next = false;
        } else if i == 0 {
            result.push(c.to_ascii_lowercase());
        } else {
            result.push(c);
        }
    }
    result
}

/// Converts a kebab-case or snake_case string into PascalCase.
pub fn to_pascal_case(s: &str) -> String {
    let mut name = to_camel_case(s);
    if let Some(first) = name.get_mut(..1) {
        first.make_ascii_uppercase();
    }
    name
}

/// Resolve aliases while preserving renamed declarations in the generated SDK.
pub fn declaration_id(resolve: &Resolve, mut id: TypeId) -> TypeId {
    while let TypeDefKind::Type(Type::Id(inner)) = resolve.types[id].kind {
        if resolve.types[id].name != resolve.types[inner].name {
            break;
        }
        id = inner;
    }
    id
}

/// Resolve through all type aliases to the underlying canonical definition.
pub fn canonical_type(resolve: &Resolve, mut id: TypeId) -> TypeId {
    while let TypeDefKind::Type(Type::Id(inner)) = resolve.types[id].kind {
        id = inner;
    }
    id
}

pub struct NamedType<'a> {
    resolve: &'a Resolve,
    id: TypeId,
    name: &'a str,
}

impl<'a> NamedType<'a> {
    pub fn get(resolve: &'a Resolve, id: TypeId) -> Option<Self> {
        let id = declaration_id(resolve, id);
        Some(Self {
            resolve,
            id,
            name: resolve.types[id].name.as_deref()?,
        })
    }

    pub fn qualified(&self) -> String {
        let resolve = self.resolve;
        let owner = match resolve.types[self.id].owner {
            TypeOwner::Interface(interface) => resolve
                .id_of(interface)
                .unwrap_or_else(|| format!("interface-{}", interface.index())),
            TypeOwner::World(world) => {
                let world = &resolve.worlds[world];
                world
                    .package
                    .map(|package| resolve.id_of_name(package, &world.name))
                    .unwrap_or_else(|| world.name.clone())
            }
            TypeOwner::None => format!("type-{}", self.id.index()),
        };
        format!("{}{}", to_pascal_case(&owner), to_pascal_case(self.name))
    }

    pub fn in_scope(&self, universe: impl IntoIterator<Item = TypeId>) -> String {
        let name = to_pascal_case(self.name);
        let collides = universe.into_iter().any(|other| {
            let other = declaration_id(self.resolve, other);
            other != self.id
                && self.resolve.types[other]
                    .name
                    .as_deref()
                    .is_some_and(|other| to_pascal_case(other) == name)
        });
        if collides { self.qualified() } else { name }
    }
}

pub struct TsNames<'a> {
    pub resolve: &'a Resolve,
    pub types: HashSet<TypeId>,
}

impl<'a> TsNames<'a> {
    pub fn new(resolve: &'a Resolve, world: &World) -> Self {
        Self {
            resolve,
            types: collect_world_types(resolve, world),
        }
    }

    pub fn name(&self, id: TypeId) -> Option<String> {
        Some(NamedType::get(self.resolve, id)?.in_scope(self.types.iter().copied()))
    }
}

pub fn collect_world_types(resolve: &Resolve, world: &World) -> HashSet<TypeId> {
    let mut live = LiveTypes::default();
    for item in world.imports.values().chain(world.exports.values()) {
        live.add_world_item(resolve, item);
    }
    live.iter()
        .map(|id| declaration_id(resolve, id))
        .filter(|&id| resolve.types[id].name.is_some())
        .collect()
}
