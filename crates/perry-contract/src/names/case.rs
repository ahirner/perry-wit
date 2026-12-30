/// Converts a kebab-case or snake_case string into camelCase.
pub fn to_camel_case(s: &str) -> String {
    convert_case(s, false)
}

/// Converts a kebab-case or snake_case string into PascalCase.
pub fn to_pascal_case(s: &str) -> String {
    convert_case(s, true)
}

fn convert_case(s: &str, pascal: bool) -> String {
    let mut capitalize_next = pascal;
    let mut result = String::new();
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
