pub(super) struct Flags {
    pub(super) global: bool,
    pub(super) ignore_case: bool,
    pub(super) dot_all: bool,
    pub(super) unicode: bool,
}

impl Flags {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.ordered()))]
    pub(super) fn ordered(&self) -> [(u8, bool); 4] {
        [
            (b'g', self.global),
            (b'i', self.ignore_case),
            (b's', self.dot_all),
            (b'u', self.unicode),
        ]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() == valid(letters@),
        out matches Ok(flags) ==> flags.represents(letters@),
))]
pub(super) fn parse(letters: &[u8]) -> Result<Flags, &'static str> {
    let mut flags = Flags {
        global: false,
        ignore_case: false,
        dot_all: false,
        unicode: false,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant valid(letters@.take(it.index@)), flags.represents(letters@.take(it.index@)),
    ))]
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
