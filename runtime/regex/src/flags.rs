pub(super) struct Flags {
    pub(super) global: bool,
    pub(super) ignore_case: bool,
    pub(super) dot_all: bool,
    pub(super) unicode: bool,
}

impl Flags {
    pub(super) fn ordered(&self) -> [(u8, bool); 4] {
        [
            (b'g', self.global),
            (b'i', self.ignore_case),
            (b's', self.dot_all),
            (b'u', self.unicode),
        ]
    }
}

pub(super) fn parse(letters: &[u8]) -> Result<Flags, &'static str> {
    let mut flags = Flags {
        global: false,
        ignore_case: false,
        dot_all: false,
        unicode: false,
    };
    for &letter in letters {
        let enabled = match letter {
            b'g' => &mut flags.global,
            b'i' => &mut flags.ignore_case,
            b's' => &mut flags.dot_all,
            b'u' => &mut flags.unicode,
            _ => return Err("Regex search supports only the u, s, g, and i flags"),
        };
        if *enabled {
            return Err("Duplicate regex flags");
        }
        *enabled = true;
    }
    Ok(flags)
}

#[cfg(test)]
mod tests {
    use super::parse;

    #[test]
    fn accepts_exact_duplicate_free_supported_flags() {
        const ALL: [u8; 4] = [b'g', b'i', b's', b'u'];
        for mask in 0u8..16 {
            let input: alloc::vec::Vec<u8> = (0..4)
                .filter(|&b| (mask & (1 << b)) != 0)
                .map(|b| ALL[b])
                .collect();
            let flags = parse(&input).unwrap();
            assert_eq!(
                flags.ordered(),
                [
                    (b'g', mask & 1 != 0),
                    (b'i', mask & 2 != 0),
                    (b's', mask & 4 != 0),
                    (b'u', mask & 8 != 0),
                ]
            );
            if let Some(&dup) = input.first() {
                let mut doubled = input.clone();
                doubled.push(dup);
                assert!(parse(&doubled).is_err());
            }
        }
        assert!(parse(b"m").is_err());
        assert!(parse(b"gy").is_err());
    }
}
