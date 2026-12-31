//! Runtime bindings of HIR import specifiers.
use perry_mir::ValueIntrinsic as Intrinsic;
use perry_wit_diagnostics::{Result, bail_unsupported};

#[derive(Clone, Copy)]
pub enum Imported<'s> {
    Timer(&'s str),
    TimeoutPromise,
    ReadFile,
    WriteFile,
    Path(Intrinsic, &'static str),
    Writable,
    Foreign(crate::wit::MemberId),
    Other,
}

#[derive(Clone, Copy)]
pub enum Module {
    Timers,
    PromiseTimers,
    Fs,
    Stream,
    Other,
}

pub(crate) fn is_foreign_source(source: &str) -> bool {
    matches!(Module::classify(source), Ok(Module::Other))
}

impl Module {
    pub fn classify(source: &str) -> Result<Self> {
        Ok(match source {
            _ if is_timer_module(source) => Self::Timers,
            "timers/promises" | "node:timers/promises" => Self::PromiseTimers,
            "fs/promises" | "node:fs/promises" => Self::Fs,
            "stream" | "node:stream" => Self::Stream,
            "fs" | "node:fs" => bail_unsupported!(
                "Unsupported filesystem import {source}: synchronous and callback APIs are not supported; use node:fs/promises"
            ),
            _ if source.starts_with("node:") || matches!(source, "process" | "crypto") => {
                bail_unsupported!(
                    "Unsupported capability import {source}: supported Node imports are callback timers from node:timers, setTimeout from node:timers/promises, asynchronous filesystem operations from node:fs/promises, Writable from node:stream, and the modules node:buffer, node:path, node:querystring and node:string_decoder"
                )
            }
            _ => Self::Other,
        })
    }

    pub fn resolve<'s>(self, source: &str, name: Option<&'s str>) -> Result<Imported<'s>> {
        use Imported::*;
        let name = match (self, name) {
            (Self::Other, _) | (Self::Timers, None) => return Ok(Other),
            (Self::Timers, Some(name)) => return Ok(Timer(name)),
            (_, Some(name)) => name,
            _ => bail_unsupported!("only named imports from {source} are supported yet"),
        };
        Ok(match (self, name) {
            (Self::PromiseTimers, "setTimeout") => TimeoutPromise,
            (Self::Fs, "readFile") => ReadFile,
            (Self::Fs, "writeFile") => WriteFile,
            (Self::Fs, "stat") => Path(Intrinsic::FsStat, "Stat"),
            (Self::Fs, "readdir") => Path(Intrinsic::FsReaddir, "Readdir"),
            (Self::Fs, "mkdir") => Path(Intrinsic::FsMkdir, "Mkdir"),
            (Self::Fs, "unlink") => Path(Intrinsic::FsUnlink, "Unlink"),
            (Self::Fs, "rmdir") => Path(Intrinsic::FsRmdir, "Rmdir"),
            (Self::Stream, "Writable") => Writable,
            _ => bail_unsupported!("{name} from {source} is not supported yet"),
        })
    }
}

pub(crate) fn is_timer_module(source: &str) -> bool {
    matches!(source, "node:timers" | "timers")
}
