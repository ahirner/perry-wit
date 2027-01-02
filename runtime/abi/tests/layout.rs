use perry_abi::{
    join::Monotone,
    json::{kind, sequence},
    layout::{
        array::{dense_capacity, dense_indices, dense_lengths},
        descriptor::{Absent, Repr},
        numeric::{Integer, Interval},
        range::{ObservedBits, Operator, Precision, Range},
    },
};

#[test]
fn rounding_precedes_low_bit_observation() {
    let n = 94_906_267_i128;
    let operand = Range::point(n);
    let rounded = (n as f64 * n as f64) as i128;
    assert_ne!(rounded, n * n);
    let product = operand.combine(Operator::Mul, operand, Precision::Double);
    assert!(Range::point(rounded).is_subset_of(product));
    assert_eq!(
        Operator::Mul.register(
            operand,
            operand,
            Integer::I32,
            Precision::Double,
            ObservedBits::Low
        ),
        None
    );
}

#[test]
fn a_mask_bounds_both_signs_but_does_not_decide_a_comparison_at_the_limit() {
    let bytes = Range::point(255).combine(Operator::And, Range::Unknown, Precision::Exact);
    assert_eq!(bytes, Range::Bounds(Integer::U8.limits()));
    assert_eq!(
        bytes
            .interval()
            .unwrap()
            .compare(Interval::point(255), true, false, false),
        None
    );
}

#[test]
fn the_largest_dense_index_fits_exactly_one_last_slot() {
    let last = dense_indices().upper as u32;
    assert_eq!(
        dense_capacity(last, last + 1),
        Some(dense_lengths().upper as u32)
    );
    assert_eq!(dense_capacity(last, last + 2), None);
}

#[test]
fn json_elements_retain_number_bits_and_use_the_destination_null_marker() {
    let bits = (-0.25_f64).to_bits();
    assert_eq!(Repr::F64.json_element(kind::NUMBER, false, 128, bits), bits);
    let target = sequence::empty_repr(sequence::empty_detail(Repr::Bool));
    let null = target.json_element(kind::NULL, true, 128, 0);
    assert_eq!(null, Absent::Null.bits(Repr::Bool).unwrap().payload());
}
