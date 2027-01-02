//! Count builds, declarations and entry points separately. Only linked exports have a theorem.
use super::*;
use std::{
    collections::BTreeMap,
    env, fs, io,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

struct EntryPoints {
    exports: usize,
    main: bool,
    initializer: bool,
    unbound_exports: bool,
}

#[derive(Default)]
struct Counts {
    unreadable: usize,
    rejected: usize,
    modules: usize,
    linked: usize,
    with_exports: usize,
    nonempty: usize,
    unsupported: usize,
    different: usize,
    export_mismatches: usize,
    budget: usize,
    link_only: usize,
    exports: usize,
    covered: usize,
    commands: usize,
    initializers: usize,
    stubs: usize,
    local: BTreeMap<&'static str, usize>,
    elapsed: Duration,
}

impl Counts {
    fn add(&mut self, entries: &EntryPoints, report: &Report, elapsed: Duration) {
        self.modules += 1;
        self.elapsed += elapsed;
        self.exports += entries.exports;
        if entries.initializer {
            self.initializers += 1;
            self.stubs += usize::from(entries.main);
        } else {
            self.commands += usize::from(entries.main);
        }
        let mut unsupported = false;
        let mut different = false;
        let mut export_mismatch = entries.unbound_exports;
        let mut budget = false;
        for outcome in &report.outcomes {
            *self.local.entry(outcome.kind()).or_default() += 1;
            match outcome {
                Judgment::Different(_) => different = true,
                Judgment::NotExported => export_mismatch = true,
                Judgment::UnsupportedSource | Judgment::UnsupportedTarget => unsupported = true,
                Judgment::OutOfBudget => budget = true,
                Judgment::NotCompiled | Judgment::Proven(..) => {}
            }
        }
        if report.linked {
            self.linked += 1;
            self.nonempty += usize::from(!report.outcomes.is_empty());
            self.covered += entries.exports;
            self.with_exports += usize::from(entries.exports != 0);
        } else if different {
            self.different += 1;
        } else if export_mismatch {
            self.export_mismatches += 1;
        } else if budget {
            self.budget += 1;
        } else if unsupported {
            self.unsupported += 1;
        } else {
            self.link_only += 1;
        }
    }

    fn print(&self, name: &str) {
        println!(
            "{name} — {} attempts, {} unreadable, {} frontend rejections, {} modules, {} linked ({} nonempty, {} with exports), {:.3} s in validator queries",
            self.unreadable + self.rejected + self.modules,
            self.unreadable,
            self.rejected,
            self.modules,
            self.linked,
            self.nonempty,
            self.with_exports,
            self.elapsed.as_secs_f64()
        );
        println!(
            "  Unlinked in priority order — {} local Different, {} export mismatches, {} over budget, {} unsupported, {} link only",
            self.different, self.export_mismatches, self.budget, self.unsupported, self.link_only
        );
        println!(
            "  Covered/uncovered — exports {}/{}, commands 0/{}, initializers 0/{}, command stubs 0/{}",
            self.covered,
            self.exports - self.covered,
            self.commands,
            self.initializers,
            self.stubs
        );
        println!("  {} local verdicts", self.local.values().sum::<usize>());
        for (verdict, count) in &self.local {
            println!("    {count:6}  {verdict}");
        }
    }
}

fn sources(dir: &Path, paths: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            sources(&path, paths)?;
        } else if kind.is_file()
            && matches!(
                path.extension().and_then(|ext| ext.to_str()),
                Some("ts" | "js" | "tsx" | "jsx" | "mjs" | "cjs")
            )
            && !path.to_string_lossy().ends_with(".d.ts")
        {
            paths.push(path);
        }
    }
    Ok(())
}

fn standalone(path: &Path) -> io::Result<String> {
    let identity = path.to_string_lossy();
    let source = fs::read_to_string(path)?;
    let types = WorldTypes::default();
    let result = perry_input::source_files::load(&source, &identity).and_then(|files| {
        let program = perry_input::prepare(&source, &identity, &files, &types, None)?;
        capture(program, &types)
    });
    Ok(result.map(Compilation::snapshot).unwrap_or_default())
}

fn measure(
    name: &str,
    mut paths: Vec<PathBuf>,
    read: impl Fn(&Path) -> io::Result<String>,
    validator: &mut Validator,
    total: &mut Counts,
) -> io::Result<()> {
    assert!(!paths.is_empty(), "no inputs for {name}");
    paths.sort();
    let mut group = Counts::default();
    for path in paths {
        let Ok(snapshot) = read(&path) else {
            group.unreadable += 1;
            total.unreadable += 1;
            continue;
        };
        if snapshot.is_empty() {
            group.rejected += 1;
            total.rejected += 1;
            continue;
        }
        let mut lines = snapshot.lines();
        let header = lines.next().ok_or(io::ErrorKind::InvalidData)?;
        let request = lines.next().ok_or(io::ErrorKind::InvalidData)?;
        let mut fields = header
            .split_whitespace()
            .map(|n| n.parse().expect("entry count"));
        let entries = EntryPoints {
            exports: usize::read(&mut fields),
            main: bool::read(&mut fields),
            initializer: bool::read(&mut fields),
            unbound_exports: bool::read(&mut fields),
        };
        assert!(fields.next().is_none());
        let start = Instant::now();
        let report = validator.query(request);
        let elapsed = start.elapsed();
        for outcome in &report.outcomes {
            let declaration = lines.next().ok_or(io::ErrorKind::InvalidData)?;
            if let Judgment::Different(instance) = outcome {
                println!(
                    "{name} {} — Different {declaration} (instance {instance})",
                    path.display()
                );
            }
        }
        assert!(lines.next().is_none());
        group.add(&entries, &report, elapsed);
        total.add(&entries, &report, elapsed);
    }
    group.print(name);
    Ok(())
}

#[test]
#[ignore = "scripts/check.sh measure supplies both suites and tracks validator RSS"]
fn build_path() -> io::Result<()> {
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(measure_suites)?
        .join()
        .expect("measurement worker failed")
}

fn measure_suites() -> io::Result<()> {
    let start = Instant::now();
    let mut validator = Validator::start();
    let mut total = Counts::default();
    if let Some(root) = env::var_os("PERRY_VALIDATE_INPUTS") {
        let mut suites = fs::read_dir(root)?.collect::<io::Result<Vec<_>>>()?;
        suites.sort_by_key(|suite| suite.file_name());
        for suite in suites {
            let paths = fs::read_dir(suite.path())?
                .map(|e| e.map(|e| e.path()))
                .collect::<io::Result<Vec<_>>>()?;
            measure(
                &suite.file_name().to_string_lossy(),
                paths,
                |path| fs::read_to_string(path),
                &mut validator,
                &mut total,
            )?;
        }
    } else {
        let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("../conformance/cases");
        let mut paths = Vec::new();
        sources(&cases, &mut paths)?;
        measure(
            "Conformance fixtures",
            paths,
            standalone,
            &mut validator,
            &mut total,
        )?;
    }
    if let Some(root) = env::var_os("PERRY_VALIDATE_CORPUS") {
        let mut paths = Vec::new();
        sources(Path::new(&root), &mut paths)?;
        measure("External", paths, standalone, &mut validator, &mut total)?;
    }
    validator.finish();
    total.print("Total");
    println!(
        "Measurement wall time {:.3} s",
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
