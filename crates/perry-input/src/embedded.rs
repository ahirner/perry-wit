//! Modules provided by the compiler.
use std::path::Path;
pub(crate) const WEB_GLOBALS: (&str, &str) = ("web:globals", include_str!("web/globals.ts"));
/// Node built-in modules implemented in TypeScript and compiled like source modules.
pub(crate) const BUILTINS: [(&str, &str); 5] = [
    ("node:buffer", include_str!("node/buffer.ts")),
    ("node:events", include_str!("node/events.ts")),
    ("node:path", include_str!("node/path.ts")),
    ("node:querystring", include_str!("node/querystring.ts")),
    (
        "node:string_decoder",
        include_str!("node/string_decoder.ts"),
    ),
];

/// Operations that call guest functions, such as getters, `toJSON` and `valueOf` methods,
/// implemented in TypeScript. Every program runs this module first; the compiler calls its
/// functions where a dynamic value needs them ([crate::services::Runtime]).
pub(crate) static RUNTIME: (&str, std::sync::LazyLock<String>) = (
    "perry:runtime",
    std::sync::LazyLock::new(|| {
        [
            perry_mir::Intrinsic::DECLARATIONS,
            concat!(
                include_str!("runtime.ts"),
                include_str!("builtins.ts"),
                crate::builtin::binary_bindings!(),
                include_str!("builtins/typed_array.ts"),
                include_str!("builtins/array.ts"),
                include_str!("builtins/collections.ts"),
                include_str!("builtins/iterator.ts"),
                include_str!("builtins/regex.ts"),
                include_str!("builtins/host.ts"),
                include_str!("builtins/reflect.ts")
            ),
        ]
        .concat()
    }),
);

/// The text of a module that the compiler provides.
pub(crate) fn embedded(path: &Path) -> Option<&'static str> {
    if path == Path::new(RUNTIME.0) {
        return Some(&RUNTIME.1);
    }
    BUILTINS
        .iter()
        .chain([&WEB_GLOBALS])
        .find(|(specifier, _)| path == Path::new(specifier))
        .map(|(_, text)| *text)
}
