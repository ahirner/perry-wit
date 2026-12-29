use super::{DecimalSyntax, parse_integer, scan_decimal, split_sign, string_to_number, to_int32};

#[test]
fn decimal_grammars_preserve_token_and_error_boundaries() {
    for (text, prefix, json) in [
        ("0", Ok(1), Ok(1)),
        ("01", Ok(2), Ok(1)),
        (".5", Ok(2), Err(0)),
        ("1.", Ok(2), Err(2)),
        ("1e", Ok(1), Err(2)),
        ("1e+tail", Ok(1), Err(3)),
        ("1.25e-2tail", Ok(7), Ok(7)),
        (".", Err(1), Err(0)),
        ("", Err(0), Err(0)),
    ] {
        for (syntax, expected) in [(DecimalSyntax::Prefix, prefix), (DecimalSyntax::Json, json)] {
            assert_eq!(
                scan_decimal::<true>(text.as_bytes(), syntax).map(|v| v.consumed),
                expected,
                "{text}"
            );
            assert_eq!(
                scan_decimal::<false>(text.as_bytes(), syntax).map(|v| v.consumed),
                expected,
                "{text}"
            );
        }
    }
}

fn check(literal: &str, expected: u64) {
    let input = std::format!("{literal}tail");
    let (negative, body) = split_sign(input.as_bytes());
    let token = scan_decimal::<false>(body, DecimalSyntax::Prefix).expect("decimal grammar");
    assert_eq!(token.consumed + 4, body.len());
    let actual = token.float(negative).expect("scanned decimal");
    assert_eq!(actual.to_bits(), expected, "{literal}: {actual:e}");
}

#[test]
fn decimal_tokens_preserve_rounding_and_sign() {
    for (literal, expected) in [
        (".5", 0x3fe0000000000000),
        ("1.", 0x3ff0000000000000),
        ("001.2", 0x3ff3333333333333),
        ("0", 0x0000000000000000),
        ("-0", 0x8000000000000000),
        ("0.0", 0x0000000000000000),
        ("1", 0x3ff0000000000000),
        ("-1", 0xbff0000000000000),
        ("0.1", 0x3fb999999999999a),
        ("0.3", 0x3fd3333333333333),
        ("1e23", 0x44b52d02c7e14af6),
        ("8.98846567431158e307", 0x7fe0000000000000),
        ("1.7976931348623157e308", 0x7fefffffffffffff),
        ("1.7976931348623158e308", 0x7fefffffffffffff),
        ("1.7976931348623159e308", 0x7ff0000000000000),
        ("2e308", 0x7ff0000000000000),
        ("4.9e-324", 0x0000000000000001),
        ("2.4703282292062327e-324", 0x0000000000000000),
        ("2.4703282292062328e-324", 0x0000000000000001),
        ("2.2250738585072011e-308", 0x000fffffffffffff),
        ("2.2250738585072012e-308", 0x0010000000000000),
        ("5e-324", 0x0000000000000001),
        ("1e-400", 0x0000000000000000),
        ("9007199254740993", 0x4340000000000000),
        ("9007199254740992.5", 0x4340000000000000),
        ("123456789012345678901234567890", 0x45f8ee90ff6c373e),
        (
            "0.000000000000000000000000000000000000001",
            0x37d5c72fb1552d83,
        ),
        ("1e1000000000000", 0x7ff0000000000000),
        ("1e-1000000000000", 0x0000000000000000),
        ("7.038531e-26", 0x3ab5c87fb0000000),
        ("3.4028235677973366e38", 0x47effffff0000000),
        (
            "1.00000000000000011102230246251565404236316680908203125",
            0x3ff0000000000000,
        ),
        (
            "1.00000000000000011102230246251565404236316680908203124",
            0x3ff0000000000000,
        ),
        (
            "1.00000000000000011102230246251565404236316680908203126",
            0x3ff0000000000001,
        ),
        (
            "100000000000000000000000000000000000000000000000000000000000000000000001e-70",
            0x4024000000000000,
        ),
        ("123.456e7", 0x41d2657900000000),
        ("0.00001234e10", 0x40fe208000000000),
        ("1E+2", 0x4059000000000000),
        ("1e-2", 0x3f847ae147ae147b),
        ("100e-2", 0x3ff0000000000000),
        ("1.000e2", 0x4059000000000000),
    ] {
        check(literal, expected);
    }
    let long = std::format!("1.{}1e0", "0".repeat(900));
    check(&long, 1.0_f64.to_bits());
    let tie = std::format!("9007199254740993{}", "0".repeat(800));
    check(&std::format!("{tie}e-800"), 0x4340000000000000);
    check(&std::format!("{tie}1e-801"), 0x4340000000000001);
}

#[test]
fn decimal_tokens_round_trip_float_bits() {
    let mut bits = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..50_000 {
        bits ^= bits << 13;
        bits ^= bits >> 7;
        bits ^= bits << 17;
        let value = f64::from_bits(bits & 0xffef_ffff_ffff_ffff);
        check(&std::format!("{value:e}"), value.to_bits());
    }
}

#[test]
fn integers_of_any_length_round_once() {
    let half_even = [
        1u64 << 53 | 1,
        1 << 53 | 3,
        (1 << 54) - 1,
        u64::MAX,
        1 << 63,
    ];
    for magnitude in half_even {
        for radix in 2..=36 {
            let mut buffer = [0; 66];
            let digits = super::format_integer(magnitude, false, radix, &mut buffer);
            let digits = core::str::from_utf8(digits).expect("integer digits are ASCII");
            for zeros in [0, 1, 30, 200, 2000] {
                for last in ["", "1"] {
                    let text = std::format!("{digits}{}{last}", "0".repeat(zeros));
                    let expected = match radix {
                        10 => text.parse().expect("decimal digits"),
                        _ if radix.is_power_of_two() => {
                            let sticky = u128::from(magnitude) << 2 | u128::from(!last.is_empty());
                            let places = (zeros + last.len()) as i32 * radix.ilog2() as i32;
                            sticky as f64 / 4.0 * 2f64.powi(places)
                        }
                        _ if zeros == 0 && last.is_empty() => magnitude as f64,
                        _ => continue,
                    };
                    let radix = f64::from(radix);
                    assert_eq!(parse_integer(&text, radix), expected, "{text} base {radix}");
                    assert_eq!(parse_integer(&std::format!("-{text}"), radix), -expected);
                }
            }
        }
    }
    assert_eq!(string_to_number(b"0x200000000000011"), 144115188075855904.0);
}

#[test]
fn float_to_int32_keeps_low_bits_across_the_i64_limit() {
    for exponent in [0, 31, 32, 52, 62, 63, 64, 82, 83, 84, 100] {
        let start = f64::from_bits((1023 + exponent) << 52);
        for offset in [-1, 0, 1, 5] {
            let value = f64::from_bits(start.to_bits().wrapping_add_signed(offset));
            for x in [value, -value] {
                assert_eq!(to_int32(x), x as i128 as i32, "{x}");
            }
        }
    }
    for value in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(to_int32(value), 0);
    }
}

#[test]
fn parse_integer_wraps_radix_by_to_int32() {
    assert_eq!(parse_integer("10", 4_294_967_298.0), 2.0);
    assert_eq!(parse_integer("0x10", 4_294_967_296.0), 16.0);
    assert!(parse_integer("10", 37.0).is_nan());
}
