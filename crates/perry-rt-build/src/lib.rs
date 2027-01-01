//! Metadata-driven builds of the runtime modules embedded in the compiler.

use perry_abi::layout;
use serde::Deserialize;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = core::result::Result<T, Box<dyn core::error::Error>>;

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
}

#[derive(Deserialize)]
struct Package {
    name: String,
    manifest_path: PathBuf,
    metadata: Option<PackageMetadata>,
}

#[derive(Deserialize)]
struct PackageMetadata {
    perry: Option<Artifacts>,
}

#[derive(Deserialize)]
struct Artifacts {
    artifacts: Vec<Artifact>,
}

#[derive(Deserialize)]
struct Artifact {
    name: String,
    profile: String,
    #[serde(default)]
    features: Vec<String>,
}

/// Build or copy the declared runtime artifacts into `output`.
pub fn build(runtime: &Path, output: &Path) -> Result<()> {
    if output.exists() {
        fs::remove_dir_all(output)?;
    }
    fs::create_dir_all(output)?;
    for input in ["Cargo.toml", "Cargo.lock", ".cargo", "undefined.txt"] {
        println!("cargo:rerun-if-changed={}", runtime.join(input).display());
    }
    println!("cargo:rerun-if-env-changed=PERRY_RUNTIME_TARGET_DIR");
    println!("cargo:rerun-if-env-changed=PERRY_PREBUILT_RUNTIME_DIR");
    println!("cargo:rerun-if-env-changed=RUSTC");
    if let Some(source) = env::var_os("PERRY_PREBUILT_RUNTIME_DIR") {
        let source = Path::new(&source);
        println!("cargo:rerun-if-changed={}", source.display());
        for entry in fs::read_dir(source)? {
            let entry = entry?;
            if entry.path().extension().is_some_and(|ext| ext == "wasm") {
                let bytes = fs::read(entry.path())?;
                store_module(&output.join(entry.file_name()), &bytes)?;
            }
        }
        return Ok(());
    }
    compile_json_codecs(runtime, output)?;
    let metadata = cargo(runtime)
        .args([
            "metadata",
            "--locked",
            "--offline",
            "--format-version=1",
            "--no-deps",
        ])
        .output()?;
    if !metadata.status.success() {
        return Err(format!(
            "read runtime metadata: {}",
            String::from_utf8_lossy(&metadata.stderr)
        )
        .into());
    }
    let metadata: Metadata = serde_json::from_slice(&metadata.stdout)?;
    for package in metadata.packages {
        println!("cargo:rerun-if-changed={}", package.manifest_path.display());
        let directory = package
            .manifest_path
            .parent()
            .ok_or("runtime package directory missing")?;
        for input in ["src", "build.rs"] {
            let input = directory.join(input);
            if input.exists() {
                println!("cargo:rerun-if-changed={}", input.display());
            }
        }
        let declared = package.metadata.and_then(|metadata| metadata.perry);
        for artifact in declared.into_iter().flat_map(|perry| perry.artifacts) {
            compile_artifact(runtime, output, &package.name, &artifact)?;
        }
    }
    Ok(())
}

fn store_module(path: &Path, bytes: &[u8]) -> Result<()> {
    use wasmparser::types::EntityType;
    let types = wasmparser::Validator::new().validate_all(bytes)?;
    let mut names: Vec<_> = types
        .as_ref()
        .core_exports()
        .ok_or("runtime artifact must be a core module")?
        .filter(|(name, ty)| {
            !name.starts_with("__") && matches!(ty, EntityType::Func(_) | EntityType::FuncExact(_))
        })
        .map(|(name, _)| name)
        .collect();
    names.sort_unstable();
    fs::write(path.with_extension("wasm.exports"), format!("&{names:?}"))?;
    fs::write(path, bytes)?;
    Ok(())
}

fn cargo(runtime: &Path) -> Command {
    let mut command = Command::new(env::var_os("CARGO").expect("Cargo did not set CARGO"));
    command
        .current_dir(runtime)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_INCREMENTAL")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("CLIPPY_ARGS");
    command
}

fn compile_artifact(
    runtime: &Path,
    output: &Path,
    package: &str,
    Artifact {
        name,
        profile,
        features,
    }: &Artifact,
) -> Result<()> {
    let mut target = env::var_os("PERRY_RUNTIME_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| output.parent().unwrap_or(output).join("runtime-build"));
    if target.is_relative() {
        target = runtime.join(target);
    }
    if !features.is_empty() {
        target.push(features.join("-"));
    }
    let undefined = runtime.join("undefined.txt");
    let mut command = cargo(runtime);
    command
        .args([
            "rustc",
            "--locked",
            "--offline",
            "--lib",
            "--profile",
            profile,
            "--package",
            package,
            "--crate-type=cdylib",
            "--target=wasm32-unknown-unknown",
            "--target-dir",
        ])
        .arg(&target);
    if !features.is_empty() {
        command.arg("--features").arg(features.join(","));
    }
    let status = command
        .args([
            "--",
            "-Clink-arg=--shared",
            "-Clink-arg=--no-entry",
            &format!("-Clink-arg=--allow-undefined-file={}", undefined.display()),
            "-Clink-arg=--import-memory",
            "-Clink-arg=--strip-debug",
        ])
        .status()?;
    if !status.success() {
        return Err(format!("compile runtime artifact {name}").into());
    }
    let bytes = fs::read(
        target
            .join("wasm32-unknown-unknown")
            .join(profile)
            .join(format!("{}.wasm", package.replace('-', "_"))),
    )?;
    store_module(&output.join(format!("{name}.wasm")), &bytes)
}

fn compile_json_codecs(runtime: &Path, output: &Path) -> Result<()> {
    use layout::{
        array,
        descriptor::{self, Codec},
        exception, record, variant,
    };
    use perry_abi::json::{kind, sequence::Event};
    let mut source = fs::read_to_string(runtime.join("json/src/decode.wat"))?;
    let decoders = (0..=descriptor::LAST_KIND)
        .map(Codec::of)
        .map(|codec| match codec {
            Codec::Number => "$number",
            Codec::Signed => "$signed",
            Codec::Unsigned => "$unsigned",
            Codec::Boolean => "$boolean",
            Codec::String => "$string",
            Codec::Value => "$value",
            Codec::Aggregate => "$aggregate",
            Codec::Empty | Codec::Opaque => "$invalid",
        })
        .collect::<Vec<_>>();
    source = source.replace("@descriptor.DECODERS@", &decoders.join(" "));
    macro_rules! constants {
        ($module:ident: $($name:ident),+ $(,)?) => { $(
            source = source.replace(concat!("@", stringify!($module), ".", stringify!($name), "@"),
                &($module::$name as i32).to_string());
        )+ };
    }
    constants!(descriptor: STRING, RECORD, ARRAY, JSON_VALUE, JSON_TUPLE, JSON_VARIANT, JSON_VALUE_UNION, JSON_CHOICE,
        JSON_DICTIONARY, TYPE_MISMATCH, UNDEFINED_ALLOWED, NULL_ALLOWED, ABSENCE_MASK, SCHEMA_MASK, COPY_CHILDREN, COPY_FIELD, COPY_ELEMENT,
        VARIANT_TAG, UNDEFINED_REF, NULL_REF, OMITTED_REF, FIELDS, FIELD_SIZE, FIELD_SCHEMA, FIELD_OFFSET,
        DICTIONARY_VALUE_SCHEMA, DICTIONARY_VALUE_OFFSET);
    constants!(array: LEN, DATA, SLOT);
    constants!(record: JSON, HEADER);
    constants!(variant: TAG, OWNER, VALUE, JSON, RETAINED_SIZE);
    constants!(exception: TAG_STRING, TYPE_ERROR);
    constants!(kind: UNDEFINED);
    constants!(Event: Item, Hole, End);
    for (name, entry) in [
        ("graph", "decode_graph"),
        ("cursor", "decode_cursor"),
        ("graph", "project_graph"),
        ("cursor", "project_cursor"),
        ("copy", "copy"),
    ] {
        let projected = entry.starts_with("project_");
        // The cursor accumulates a boolean per field. Graph decoding propagates exceptions.
        let mismatch = if name == "cursor" {
            1
        } else {
            layout::descriptor::SCHEMA_FAILURE
        };
        let mut source = source
            .replace("@input.MISMATCH@", &mismatch.to_string())
            .replace("@input.NAME@", entry)
            .replace("@input.MODE@", name);
        for (section, enabled) in [
            ("PROJECT", projected),
            ("SELECT", projected && name == "graph"),
            ("CURSOR", name == "cursor"),
            ("GRAPH", name == "graph"),
            ("NATIVE", name == "copy"),
            ("PARSED", name != "copy"),
            ("IMMEDIATE", name != "cursor"),
        ] {
            // WAT block comments nest, so disabled sections can contain other sections.
            // Named branch targets let the WAT parser resolve labels after selection.
            source = source
                .replace(
                    &format!("@input.{section}@"),
                    if enabled { "" } else { "(;" },
                )
                .replace(
                    &format!("@input.END_{section}@"),
                    if enabled { "" } else { ";)" },
                );
        }
        if source.contains('@') {
            return Err(format!("unresolved JSON codec constant in {name}").into());
        }
        let bytes = wat::parse_str(source)?;
        let file = if projected { entry } else { name };
        store_module(&output.join(format!("json-{file}.wasm")), &bytes)?;
    }
    Ok(())
}
