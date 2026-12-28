/// Converts a kebab-case or snake_case string into camelCase.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == spelling(s@,false).0))]
pub fn to_camel_case(s: &str) -> String {
    convert_case(s, false)
}

/// Converts a kebab-case or snake_case string into PascalCase.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == spelling(s@,true).0))]
pub fn to_pascal_case(s: &str) -> String {
    convert_case(s, true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == spelling(s@,pascal).0))]
fn convert_case(s: &str, pascal: bool) -> String {
    let mut capitalize_next = pascal;
    let mut result = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant (result@,capitalize_next) == spelling(s@.take(it.index@ as int),pascal)))]
    for (i, c) in s.chars().enumerate() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(i<s@.len() && s@[i as int]==c);
            assert(s@.take(i+1).drop_last() =~= s@.take(i as int));
            assert(s@.take(i+1).last() == c);
        }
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
    #[cfg(verus_keep_ghost)]
    proof_decl! { assert(s@.take(s@.len() as int)==s@); }
    result
}
