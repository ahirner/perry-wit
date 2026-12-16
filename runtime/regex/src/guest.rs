use super::{Error, Result, compile, flags, parse, source};
use alloc::vec::Vec;
use perry_rt_sys::{self as runtime, layout::regex::Regex};

fn construct(pattern: &str, options: &str) -> Result<*mut Regex> {
    let parsed = parse(pattern, options)?;
    let mut alphabets = Vec::new();
    let mut program = compile(&parsed, options.contains('g'), |offset, bytes| {
        alphabets.push((offset, bytes));
        0
    })?;
    // Keep the tables and their byte classes in one collectible allocation.
    let mut start = program.len();
    for (_, bytes) in &alphabets {
        program.extend_from_slice(bytes);
    }
    let storage = runtime::copy_bytes(&program);
    for (offset, bytes) in alphabets {
        let address = storage[start..].as_ptr() as u32;
        storage[offset..offset + 4].copy_from_slice(&address.to_le_bytes());
        start += bytes.len();
    }
    let regex = runtime::object!(Regex; program, source, flags);
    unsafe {
        regex.write(Regex {
            program: storage.as_ptr(),
            source: runtime::from_bytes(source(pattern).as_bytes()),
            flags: runtime::from_bytes(flags(options).as_bytes()),
            last_index: 0.0,
        });
    }
    Ok(regex)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn std_regex_compile(pattern: *mut u8, options: *mut u8) -> *mut Regex {
    // All guest strings are validated UTF-8.
    let text = |p| unsafe { core::str::from_utf8_unchecked(runtime::bytes(p)) };
    match construct(text(pattern), text(options)) {
        Ok(regex) => regex,
        Err(Error::Build(message) | Error::Unsupported(message)) => {
            runtime::raise_string(
                runtime::SYNTAX_ERROR,
                runtime::from_bytes(message.as_bytes()),
            );
            core::ptr::null_mut()
        }
    }
}
