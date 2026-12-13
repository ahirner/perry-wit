;; Descriptor decoding is atomic: allocations do not collect, and the caller owns the safepoint.
;; Decode returns payload bits, delayed failure/status, and a NumericType tag.
;; Input sections are selected before parsing; mode carries the native-copy plan address.
(module
  (import "env" "memory" (memory 0))
  (import "__perry_helper" "perry_alloc_shaped" (func $allocate (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_status" (func $status (result i32)))
  (import "__perry_helper" "perry_exception_new" (func $exception (param i32 i32 i64) (result i32)))
  (import "__perry_helper" "perry_exception_raise" (func $raise (param i32) (result i32)))
  (import "__perry_helper" "perry_string_compare" (func $string-compare (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_array_new_typed" (func $array-new (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_array_grow_typed" (func $array-grow (param i32 i32)))
  (import "__perry_helper" "perry_array_hole" (func $array-hole (param i32 i32 i32)))
  (import "__perry_helper" "std_json_data" (func $graph-data (param i32) (result i32)))
  (import "__perry_helper" "std_json_snapshot" (func $graph-snapshot (param i32) (result i32)))
  (import "__perry_helper" "std_json_native_origin" (func $graph-origin (param i32 i32) (result i32)))
  (import "__perry_helper" "std_json_require_number" (func $graph-number (param i32) (result f64)))
  (import "__perry_helper" "std_json_to_bool" (func $graph-bool (param i32) (result i32)))
  (import "__perry_helper" "std_json_to_string" (func $graph-string (param i32) (result i32)))
  (import "__perry_helper" "std_json_to_i64" (func $graph-i64 (param i32) (result i64)))
  (import "__perry_helper" "std_json_to_u64" (func $graph-u64 (param i32) (result i64)))
  (import "__perry_helper" "std_json_is_null" (func $graph-null (param i32) (result i32)))
  (import "__perry_helper" "std_json_require_object" (func $graph-object (param i32)))
  (import "__perry_helper" "std_json_length" (func $graph-length (param i32) (result i32)))
  (import "__perry_helper" "std_json_element" (func $graph-element (param i32 i32) (result i32)))
  (import "__perry_helper" "std_json_property_read" (func $graph-member (param i32 i32 i32) (result i32)))
  (import "__perry_helper" "std_json_field" (func $graph-field (param i32 i32) (result i32)))
  (import "__perry_helper" "std_json_keys" (func $graph-keys (param i32) (result i32)))
  (import "__perry_helper" "std_json_type_of" (func $graph-type (param i32) (result i32)))
  (import "__perry_helper" "std_json_record_retain" (func $record-retain (param i32 i32 i32 i32)))
  (import "__perry_helper" "std_json_record_spread" (func $record-copy-order (param i32 i32 i32 i32 i32 i32)))
  (import "__perry_helper" "std_json_record_field" (func $record-field (param i32 i32 i32 i32 i32)))
  (import "__perry_helper" "json_cursor_byte" (func $cursor-byte (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_consume" (func $cursor-consume (param i32 i32)))
  (import "__perry_helper" "json_cursor_number" (func $cursor-number (param i32) (result f64)))
  (import "__perry_helper" "json_cursor_i64" (func $cursor-i64 (param i32) (result i64)))
  (import "__perry_helper" "json_cursor_u64" (func $cursor-u64 (param i32) (result i64)))
  (import "__perry_helper" "json_cursor_failed" (func $cursor-failed (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_boolean" (func $cursor-bool (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_string" (func $cursor-string (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_discard" (func $cursor-discard (param i32)))
  (import "__perry_helper" "json_cursor_value" (func $cursor-value (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_graph" (func $cursor-graph (param i32) (result i32)))
  (import "__perry_helper" "json_cursor_extra" (func $cursor-extra (param i32)))
  (import "__perry_helper" "json_cursor_record" (func $cursor-record (param i32 i32)))
  (import "__perry_helper" "json_cursor_tail" (func $cursor-tail (param i32 i32 i32) (result i32)))
  (import "__perry_helper" "json_cursor_seek" (func $cursor-seek (param i32 i32) (result i32)))
  (import "__perry_helper" "json_cursor_key" (func $cursor-key (param i32 i32 i32 i32) (result i32)))

  ;; Each carrier has consecutive undefined, null, and omitted encodings.
  (func $absence-base (param $kind i32) (result i64)
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.NUMBER@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@)))
      (then (return (i64.const @descriptor.UNDEFINED_BITS@))))
    (select (i64.const @descriptor.UNDEFINED_BOOL@) (i64.const 0) (i32.eq (local.get $kind) (i32.const @descriptor.BOOLEAN@))))

  (func $absent-bits (param $schema i32) (param $tag i32) (result i64)
    (i64.add (call $absence-base (i32.load (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@))))
      (i64.extend_i32_u (i32.sub (local.get $tag) (i32.const @numeric.UNDEFINED@)))))

  ;; Schema references carry allowed absence in their low two bits; base descriptors stay aligned.
  ;; 0 = present, 1 = undefined/omitted, 2 = null. Disallowed sentinels remain ordinary values.
  (func $native-absence (param $schema i32) (param $bits i64) (param $tag i32) (result i32)
    (local $flags i32) (local $kind i32) (local $offset i64)
    (local.set $flags (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@)))
    (local.set $kind (i32.load (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VALUE@))
      (then (return (i64.eqz (local.get $bits)))))
    (if (i32.eqz (local.get $flags)) (then (return (i32.const 0))))
    (local.set $offset (if (result i64) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@))
      (then (i64.extend_i32_u (i32.sub (local.get $tag) (i32.const @numeric.UNDEFINED@))))
      (else (i64.sub (local.get $bits) (call $absence-base (local.get $kind))))))
    (if (i64.gt_u (local.get $offset) (i64.const 2)) (then (return (i32.const 0))))
    (i32.and (local.get $flags)
      (select (i32.const @descriptor.NULL_ALLOWED@) (i32.const @descriptor.UNDEFINED_ALLOWED@) (i64.eq (local.get $offset) (i64.const 1)))))

  (func $metadata (param $schema i32) (result i32)
    (i32.add (local.get $schema) (i32.add (i32.const 8) (i32.mul (i32.load offset=4 (local.get $schema)) (i32.const 12)))))

  (func $slot (param $data i32) (param $index i32) (param $elements i32) (result i32)
    (i32.add (local.get $data) (i32.mul (local.get $index)
        (select (i32.const @array.NUMERIC_SLOT@) (i32.const @array.SLOT@) (i32.eq (local.get $elements) (i32.const @array.NUMERIC_ELEMENTS@))))))

  (func $store (param $schema i32) (param $slot i32) (param $bits i64) (param $tag i32)
    (local.set $schema (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@)))
    (if (i32.eq (i32.load (local.get $schema)) (i32.const @descriptor.JSON_NUMERIC@))
      (then
        (i32.store (local.get $slot) (local.get $tag))
        (i64.store offset=8 (local.get $slot) (local.get $bits)))
      (else (i64.store (local.get $slot) (local.get $bits)))))

  (func $load (param $schema i32) (param $slot i32) (result i64 i32)
    (local $kind i32) (local $bits i64) (local $shift i64)
    (local.set $schema (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@)))
    (local.set $kind (i32.load (local.get $schema)))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@))
      (then (return (i64.load offset=8 (local.get $slot)) (i32.load (local.get $slot)))))
    (local.set $bits (i64.load (local.get $slot)))
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.SIGNED_INT@)) (i32.eq (local.get $kind) (i32.const @descriptor.UNSIGNED_INT@)))
      (then
        (local.set $shift (i64.extend_i32_u (i32.sub (i32.const 64) (i32.load offset=4 (local.get $schema)))))
        (local.set $bits (i64.shl (local.get $bits) (local.get $shift)))
        (local.set $bits (select (i64.shr_s (local.get $bits) (local.get $shift))
            (i64.shr_u (local.get $bits) (local.get $shift)) (i32.eq (local.get $kind) (i32.const @descriptor.SIGNED_INT@)))))
      (else
        (if (i32.ne (local.get $kind) (i32.const @descriptor.NUMBER@))
          (then (local.set $bits (i64.extend_i32_u (i32.wrap_i64 (local.get $bits))))))))
    (local.get $bits) (i32.const 0))

  (func $missing (param $schema i32) (param $omitted i32) (result i64 i32 i32)
    (local $tag i32)
    (if (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@))
      (then
        (local.set $tag (select (i32.const @numeric.OMITTED@) (i32.const @numeric.UNDEFINED@) (local.get $omitted)))
        (return (call $absent-bits (local.get $schema) (local.get $tag))
          (i32.eqz (i32.and (local.get $schema) (i32.const @descriptor.UNDEFINED_ALLOWED@))) (local.get $tag))))
    (i64.const 0) (i32.ne (i32.load (local.get $schema)) (i32.const @descriptor.JSON_VALUE@)) (i32.const 0))

  (func $record-new (param $schema i32) (param $flags i32) (result i32)
    (local $metadata i32) (local $object i32)
    (local.set $metadata (call $metadata (local.get $schema)))
    (local.set $object (call $allocate
        (i32.add (i32.load (local.get $metadata)) (select (i32.load offset=4 (local.get $schema)) (i32.const 0) (local.get $flags)))
        (i32.load offset=4 (local.get $metadata))))
    (i64.store (local.get $object) (i64.const 0))
    (local.get $object))

  (func $finite (param $kind i32) (param $bits i64) (param $tag i32) (result i32)
    (i32.or
      (i32.eqz (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.NUMBER@))
          (i32.and (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@)) (i32.eqz (local.get $tag)))))
      (f64.lt (f64.abs (f64.reinterpret_i64 (local.get $bits))) (f64.const inf))))

  (func $number (param $kind i32) (param $bits i64) (param $tag i32) (result f64)
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@))
      (then
        (if (i32.eqz (local.get $tag)) (then (return (f64.reinterpret_i64 (local.get $bits)))))
        (return (select (f64.convert_i64_s (local.get $bits)) (f64.convert_i64_u (local.get $bits))
            (i32.and (local.get $tag) (i32.const 1))))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.SIGNED_INT@)) (then (return (f64.convert_i64_s (local.get $bits)))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.UNSIGNED_INT@)) (then (return (f64.convert_i64_u (local.get $bits)))))
    (f64.reinterpret_i64 (local.get $bits)))

  (func $native (param $schema i32) (param $bits i64) (param $plan i32) (param $tag i32) (param $position i32)
    (result i64 i32 i32 i32)
    (local $source i32) (local $source-kind i32) (local $target-kind i32)
    (local $source-flags i32) (local $target-flags i32) (local $undefined i32) (local $null i32)
    (local $omitted i32) (local $nonfinite i32)
    (local.set $source (i32.load offset=4 (local.get $plan)))
    (local.set $source-kind (i32.load (i32.and (local.get $source) (i32.const @descriptor.SCHEMA_MASK@))))
    (local.set $target-kind (i32.load (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@))))
    (local.set $source-flags (i32.and (local.get $source) (i32.const @descriptor.ABSENCE_MASK@)))
    (local.set $target-flags (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@)))
    (if (i32.or (local.get $source-flags) (local.get $target-flags))
      (then
        (if (local.get $source-flags)
          (then
            (local.set $undefined (call $native-absence (local.get $source) (local.get $bits) (local.get $tag)))
            (local.set $null (i32.eq (local.get $undefined) (i32.const 2)))
            (local.set $undefined (i32.eq (local.get $undefined) (i32.const 1)))))
        (local.set $nonfinite (i32.and (i32.eqz (i32.or (local.get $undefined) (local.get $null)))
            (i32.eqz (call $finite (local.get $source-kind) (local.get $bits) (local.get $tag)))))
        (local.set $null (i32.or (local.get $null) (local.get $nonfinite)))
        (if (i32.or (local.get $undefined) (local.get $null))
          (then
            (if (local.get $target-flags)
              (then
                (local.set $omitted (i32.and (i32.and (local.get $undefined) (i32.eq (local.get $position) (i32.const 1)))
                    (i32.and (local.get $target-flags) (i32.const @descriptor.UNDEFINED_ALLOWED@))))
                (local.set $null (i32.and
                    (i32.or (local.get $null) (i32.and (local.get $undefined) (i32.eq (local.get $position) (i32.const 2))))
                    (i32.ne (i32.and (local.get $target-flags) (i32.const @descriptor.NULL_ALLOWED@)) (i32.const 0))))
                (if (i32.or (local.get $omitted) (local.get $null))
                  (then (return
                      (call $absent-bits (local.get $schema) (select (i32.const @numeric.OMITTED@) (i32.const @numeric.NULL@) (local.get $omitted)))
                      (i32.const 0) (select (i32.const @numeric.OMITTED@) (i32.const @numeric.NULL@) (local.get $omitted)) (i32.const 1))))))
            (return (i64.const 0) (select (i32.const @descriptor.COPY_NONFINITE@)
                (select (i32.const @descriptor.COPY_UNDEFINED@) (i32.const @descriptor.COPY_ABSENT@)
                  (i32.and (local.get $undefined) (i32.and (local.get $target-flags) (i32.const @descriptor.UNDEFINED_ALLOWED@))))
                (local.get $nonfinite)) (i32.const 0) (i32.const 1))))
    ))
    (if (i32.or (i32.eq (local.get $target-kind) (i32.const @descriptor.NUMBER@)) (i32.eq (local.get $target-kind) (i32.const @descriptor.JSON_NUMERIC@)))
      (then
        (if (i32.eqz (call $finite (local.get $source-kind) (local.get $bits) (local.get $tag)))
          (then (return (i64.const 0) (i32.const @descriptor.COPY_NONFINITE@) (i32.const 0) (i32.const 1))))
        (return (i64.reinterpret_f64 (f64.add (call $number (local.get $source-kind) (local.get $bits) (local.get $tag)) (f64.const 0)))
          (i32.const 0) (i32.const 0) (i32.const 1))))
    (local.get $bits) (i32.const 0) (i32.const 0)
    (i32.or (i32.le_u (local.get $target-kind) (i32.const @descriptor.STRING@))
      (i32.or (i32.eq (local.get $target-kind) (i32.const @descriptor.SIGNED_INT@)) (i32.eq (local.get $target-kind) (i32.const @descriptor.UNSIGNED_INT@)))))

  (func $scalar (param $kind i32) (param $source i32) (param $mode i32) (result i64 i32 i32)
    (local $bits i64)
    @input.CURSOR@
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.NUMBER@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@)))
      (then (local.set $bits (i64.reinterpret_f64 (call $cursor-number (local.get $source)))))
      (else (if (i32.eq (local.get $kind) (i32.const @descriptor.BOOLEAN@))
          (then (local.set $bits (i64.extend_i32_u (call $cursor-bool (local.get $source)))))
          (else (if (i32.eq (local.get $kind) (i32.const @descriptor.STRING@))
              (then (local.set $bits (i64.extend_i32_u (call $cursor-string (local.get $source)))))
              (else (if (i32.eq (local.get $kind) (i32.const @descriptor.SIGNED_INT@))
                  (then (local.set $bits (call $cursor-i64 (local.get $source))))
                  (else (if (i32.eq (local.get $kind) (i32.const @descriptor.UNSIGNED_INT@))
                      (then (local.set $bits (call $cursor-u64 (local.get $source))))
                      (else (local.set $bits (i64.extend_i32_u (call $cursor-value (local.get $source))))))))))))))
    (return (local.get $bits) (call $cursor-failed (local.get $source)) (i32.const 0))
    @input.END_CURSOR@
    @input.GRAPH@
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.NUMBER@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@)))
      (then (local.set $bits (i64.reinterpret_f64 (call $graph-number (local.get $source)))))
      (else (if (i32.eq (local.get $kind) (i32.const @descriptor.BOOLEAN@))
          (then (local.set $bits (i64.extend_i32_u (call $graph-bool (local.get $source)))))
          (else (if (i32.eq (local.get $kind) (i32.const @descriptor.STRING@))
              (then (local.set $bits (i64.extend_i32_u (call $graph-string (local.get $source)))))
              (else (if (i32.eq (local.get $kind) (i32.const @descriptor.SIGNED_INT@))
                  (then (local.set $bits (call $graph-i64 (local.get $source))))
                  (else (if (i32.eq (local.get $kind) (i32.const @descriptor.UNSIGNED_INT@))
                      (then (local.set $bits (call $graph-u64 (local.get $source))))
                      (else (local.set $bits (i64.extend_i32_u (local.get $source)))))))))))))
    @input.END_GRAPH@
    (local.get $bits) (call $status) (i32.const 0))

  (func $field (param $schema i32) (param $index i32) (result i32)
    (i32.add (local.get $schema) (i32.add (i32.const @descriptor.FIELDS@) (i32.mul (local.get $index) (i32.const @descriptor.FIELD_SIZE@)))))

  (func $record (param $schema i32) (param $source i32) (param $mode i32) (param $first i32) (param $tuple i32)
    (result i64 i32 i32)
    (local $count i32) (local $metadata i32) (local $table i32) (local $object i32) (local $errors i32)
    (local $index i32) (local $field i32) (local $child i32) (local $slot i32) (local $plan i32)
    (local $bits i64) (local $tag i32) (local $failed i32) (local $remaining i32) (local $residue i32)
    (local $input i32) (local $entry i32) (local $source-schema i32) (local $present i32)
    (local.set $count (i32.load offset=4 (local.get $schema)))
    (local.set $metadata (call $metadata (local.get $schema)))
    (local.set $table (i32.load offset=8 (local.get $metadata)))
    (local.set $object (call $record-new (local.get $schema) (i32.eqz (local.get $tuple))))
    (local.set $errors (i32.add (local.get $object) (i32.load (local.get $metadata))))
    (block $initialized
      (loop $initialize
        (br_if $initialized (i32.ge_u (local.get $index) (local.get $count)))
        (local.set $field (call $field (local.get $schema) (local.get $index)))
        (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
        (call $missing (local.get $child) (i32.const 1))
        local.set $tag local.set $failed local.set $bits
        (call $store (local.get $child) (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits) (local.get $tag))
        (if (i32.eqz (local.get $tuple))
          (then (i32.store8 (i32.add (local.get $errors) (local.get $index)) (local.get $failed))))
        (local.set $index (i32.add (local.get $index) (i32.const 1)))
        (br $initialize)))
    @input.CURSOR@
    (if (i32.eqz (local.get $tuple))
      (then
        (local.set $remaining (i32.load offset=12 (local.get $metadata)))
        (block $close
          (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
          (loop $members
            (local.set $index (call $cursor-key (local.get $source) (local.get $table) (local.get $count) (i32.const 1)))
            (if (i32.lt_u (local.get $index) (local.get $count))
              (then
                (local.set $field (call $field (local.get $schema) (local.get $index)))
                (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
                (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 0) (i32.const 1))
                local.set $tag local.set $failed local.set $bits
                (call $store (local.get $child) (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits) (local.get $tag))
                (local.set $slot (i32.add (local.get $errors) (local.get $index)))
                (local.set $remaining (i32.add (i32.sub (local.get $remaining) (i32.load8_u (local.get $slot))) (local.get $failed)))
                (i32.store8 (local.get $slot) (local.get $failed)))
              (else (call $cursor-extra (local.get $source))))
            (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
            (call $cursor-consume (local.get $source) (i32.const 44))
            (br $members)))
        (call $cursor-record (local.get $source) (local.get $object))
        (call $cursor-consume (local.get $source) (i32.const 125))
        (return (i64.extend_i32_u (local.get $object)) (i32.ne (local.get $remaining) (i32.const 0)) (i32.const 0))))
    @input.END_CURSOR@
    (local.set $index (i32.const 0))
    (block $fields-done
      (loop $fields
        (br_if $fields-done (i32.ge_u (local.get $index) (local.get $count)))
        (local.set $field (call $field (local.get $schema) (local.get $index)))
        (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
        (block $decoded (result i64 i32 i32)
          @input.NATIVE@
          (local.set $entry (i32.add (local.get $mode) (i32.add (i32.const 8) (i32.mul (local.get $index) (i32.const 8)))))
          (local.set $plan (i32.load (local.get $entry)))
          (if (i32.eqz (local.get $plan)) (then (call $missing (local.get $child) (i32.const 1)) (br $decoded)))
          (call $load (i32.load offset=4 (local.get $plan)) (i32.add (local.get $source) (i32.load offset=4 (local.get $entry))))
          local.set $tag local.set $bits
          (call $decode (local.get $child) (local.get $bits) (local.get $plan) (local.get $tag)
            (select (i32.const 2) (i32.const 1) (local.get $tuple)))
          (br $decoded)
          @input.END_NATIVE@
          @input.CURSOR@
          (if (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93))
            (then (call $missing (local.get $child) (i32.const 0)) (br $decoded)))
          (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 0) (i32.const 2))
          (if (i32.eq (call $cursor-byte (local.get $source)) (i32.const 44))
            (then (call $cursor-consume (local.get $source) (i32.const 44))))
          (br $decoded)
          @input.END_CURSOR@
          @input.GRAPH@
          (if (local.get $tuple)
            (then (local.set $input (call $graph-element (local.get $source) (local.get $first))))
            (else (local.set $input (call $graph-field (local.get $source) (i32.load (local.get $field))))))
          (call $decode (local.get $child) (i64.extend_i32_u (local.get $input)) (local.get $mode) (i32.const 0) (i32.const 0))
          (br $decoded)
          @input.END_GRAPH@
          (i64.const 0) (i32.const 0) (i32.const 0))
        local.set $tag local.set $failed local.set $bits
        @input.IMMEDIATE@
        (if (local.get $failed)
          (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
        @input.END_IMMEDIATE@
        (local.set $remaining (i32.or (local.get $remaining) (local.get $failed)))
        (call $store (local.get $child) (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits) (local.get $tag))
        @input.GRAPH@
        (if (local.get $tuple)
          (then (local.set $first (i32.add (local.get $first) (i32.const 1)))))
        @input.END_GRAPH@
        (local.set $index (i32.add (local.get $index) (i32.const 1)))
        (br $fields)))
    @input.CURSOR@
    (block $tail-done
      (br_if $tail-done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
      (loop $tail
        (local.set $residue (call $cursor-tail (local.get $source) (local.get $residue) (local.get $count)))
        (br_if $tail-done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
        (call $cursor-consume (local.get $source) (i32.const 44))
        (br $tail)))
    (i32.store offset=@record.JSON@ (local.get $object) (local.get $residue))
    (call $cursor-consume (local.get $source) (i32.const 93))
    @input.END_CURSOR@
    @input.NATIVE@
    (if (i32.eqz (local.get $tuple))
      (then
        (local.set $source-schema (i32.and (i32.load offset=4 (local.get $mode)) (i32.const @descriptor.SCHEMA_MASK@)))
        (call $record-copy-order (local.get $object) (local.get $source) (local.get $table) (local.get $count)
          (i32.load offset=8 (call $metadata (local.get $source-schema))) (i32.load offset=4 (local.get $source-schema)))
        (local.set $index (i32.const 0))
        (block $order-done
          (loop $order
            (br_if $order-done (i32.ge_u (local.get $index) (local.get $count)))
            (local.set $field (call $field (local.get $schema) (local.get $index)))
            (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
            (if (i32.and (local.get $child) (i32.const @descriptor.UNDEFINED_ALLOWED@))
              (then
                (call $load (local.get $child) (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))))
                local.set $tag local.set $bits
                (local.set $present (i32.ne (call $native-absence (local.get $child) (local.get $bits) (local.get $tag)) (i32.const 1)))
                (call $record-field (local.get $object) (local.get $table) (local.get $count) (i32.load (local.get $field)) (local.get $present))))
            (local.set $index (i32.add (local.get $index) (i32.const 1)))
            (br $order)))))
    @input.END_NATIVE@
    @input.PARSED@
    @input.GRAPH@
    (if (local.get $tuple)
      (then (i32.store offset=@record.JSON@ (local.get $object) (local.get $source)))
      (else (call $record-retain (local.get $object) (local.get $source) (local.get $table) (local.get $count))))
    @input.END_GRAPH@
    @input.END_PARSED@
    (i64.extend_i32_u (local.get $object)) (local.get $remaining) (i32.const 0))

  (func $append (param $array i32) (param $elements i32) (param $child i32) (param $bits i64) (param $tag i32)
    (local $length i32) (local $hole i32)
    (local.set $length (i32.load offset=@array.LEN@ (local.get $array)))
    (if (i32.eq (local.get $length) (i32.load offset=@array.CAP@ (local.get $array)))
      (then (call $array-grow (local.get $array) (local.get $elements))))
    (call $store (local.get $child) (call $slot (i32.load offset=@array.DATA@ (local.get $array)) (local.get $length) (local.get $elements))
      (local.get $bits) (local.get $tag))
    (i32.store offset=@array.LEN@ (local.get $array) (i32.add (local.get $length) (i32.const 1)))
    (if (i32.load offset=@array.HOLES@ (local.get $array))
      (then
        (local.set $hole (i32.add (i32.load offset=@array.HOLES@ (local.get $array)) (i32.shr_u (local.get $length) (i32.const 3))))
        (i32.store8 (local.get $hole) (i32.and (i32.load8_u (local.get $hole))
          (i32.rotl (i32.const -2) (i32.and (local.get $length) (i32.const 7))))))))

  @input.GRAPH@
  (func (export "json_array_append") (param $array i32) (param $schema i32) (param $value i32) (result i32)
    (local $bits i64) (local $failed i32) (local $tag i32)
    (call $decode (i32.load offset=4 (local.get $schema)) (i64.extend_i32_u (local.get $value)) (i32.const 0) (i32.const 0) (i32.const 0))
    local.set $tag local.set $failed local.set $bits
    (if (i32.eqz (local.get $failed))
      (then (call $append (local.get $array) (i32.load offset=8 (local.get $schema)) (i32.load offset=4 (local.get $schema)) (local.get $bits) (local.get $tag))))
    (local.get $failed))
  @input.END_GRAPH@

  (func $array (param $schema i32) (param $source i32) (param $mode i32) (param $first i32) (param $dictionary i32)
    (result i64 i32 i32)
    (local $child i32) (local $elements i32) (local $array i32) (local $keys i32) (local $index i32) (local $holes i32) (local $hole i32)
    (local $plan i32) (local $source-schema i32) (local $source-elements i32) (local $source-data i32)
    (local $slot i32) (local $key i32) (local $object i32) (local $value-schema i32)
    (local $bits i64) (local $tag i32) (local $failed i32) (local $errors i32) (local $length i32)
    (local $position i32) (local $count i32)
    (local.set $child (i32.load offset=4 (local.get $schema)))
    (local.set $elements (i32.load offset=8 (local.get $schema)))
    (local.set $array (call $array-new (i32.const 0) (local.get $elements)))
    @input.NATIVE@
    (local.set $plan (i32.load offset=8 (local.get $mode)))
    (local.set $source-schema (i32.load offset=4 (local.get $plan)))
    (local.set $source-elements (i32.load offset=8 (i32.and (i32.load offset=4 (local.get $mode)) (i32.const @descriptor.SCHEMA_MASK@))))
    (local.set $source-data (i32.load offset=@array.DATA@ (local.get $source)))
    @input.END_NATIVE@
    @input.GRAPH@
    (if (local.get $dictionary)
      (then
        (local.set $keys (call $graph-keys (local.get $source)))
        (local.set $value-schema (i32.load offset=@descriptor.DICTIONARY_VALUE_SCHEMA@ (local.get $child))))
      (else
        (local.set $count (call $graph-length (local.get $source)))
        (local.set $position (local.get $first))))
    @input.END_GRAPH@
    @input.CURSOR@
    (local.set $index (local.get $source))
    @input.END_CURSOR@
    (block $done
      (loop $head
        @input.NATIVE@
        (br_if $done (i32.ge_u (local.get $index) (i32.load offset=@array.LEN@ (local.get $source))))
        (local.set $holes (i32.load offset=@array.HOLES@ (local.get $source)))
        (local.set $hole (i32.const 0))
        (if (local.get $holes) (then
          (local.set $hole (i32.and (i32.shr_u (i32.load8_u (i32.add (local.get $holes) (i32.shr_u (local.get $index) (i32.const 3)))) (i32.and (local.get $index) (i32.const 7))) (i32.const 1)))))
        @input.END_NATIVE@
        @input.CURSOR@
        (br_if $done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
        @input.END_CURSOR@
        @input.GRAPH@
        (if (local.get $dictionary)
          (then (br_if $done (i32.ge_u (local.get $index) (i32.load offset=@array.LEN@ (local.get $keys)))))
          (else
            (br_if $done (i32.ge_u (local.get $position) (local.get $count)))
            (local.set $index (call $graph-element (local.get $source) (local.get $position)))))
        @input.END_GRAPH@
        (loop $item
          (block $read
            @input.NATIVE@
            (if (local.get $hole) (then
              (local.set $tag (i32.const @numeric.NULL@))
              (local.set $bits (call $absent-bits (local.get $child) (local.get $tag)))
              (local.set $failed (select (i32.const 0) (i32.const @descriptor.COPY_ABSENT@)
                (i32.and (local.get $child) (i32.const @descriptor.NULL_ALLOWED@))))
              (br $read)))
            (local.set $slot (call $slot (local.get $source-data) (local.get $index) (local.get $source-elements)))
            (call $load (local.get $source-schema) (local.get $slot))
            local.set $tag local.set $bits
            (call $decode (local.get $child) (local.get $bits) (local.get $plan) (local.get $tag) (i32.const 2))
            local.set $tag local.set $failed local.set $bits
            (br $read)
            @input.END_NATIVE@
            @input.GRAPH@
            (if (local.get $dictionary)
              (then
                (local.set $key (i32.load (i32.add (i32.load offset=@array.DATA@ (local.get $keys)) (i32.mul (local.get $index) (i32.const 8)))))
                (call $decode (local.get $value-schema) (i64.extend_i32_u (call $graph-field (local.get $source) (local.get $key)))
                  (local.get $mode) (i32.const 0) (i32.const 0))
                local.set $tag local.set $failed local.set $bits
                (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
                (local.set $object (call $record-new (local.get $child) (i32.const 0)))
                (i64.store offset=@record.HEADER@ (local.get $object) (i64.extend_i32_u (local.get $key)))
                (call $store (local.get $value-schema) (i32.add (local.get $object) (i32.load offset=@descriptor.DICTIONARY_VALUE_OFFSET@ (local.get $child))) (local.get $bits) (local.get $tag))
                (local.set $bits (i64.extend_i32_u (local.get $object)))
                (local.set $tag (i32.const 0))
                (br $read)))
            ;; A snapshot marks holes `ABSENT`; the decoded array keeps them as holes.
            (if (i32.eqz (i32.load (local.get $index)))
              (then
                (call $array-hole (local.get $array) (i32.load offset=@array.LEN@ (local.get $array)) (local.get $elements))
                (local.set $position (i32.add (local.get $position) (i32.const 1)))
                (br $head)))
            @input.END_GRAPH@
            @input.PARSED@
            (call $decode (local.get $child) (i64.extend_i32_u (local.get $index)) (local.get $mode) (i32.const 0) (i32.const 0))
            local.set $tag local.set $failed local.set $bits
            @input.END_PARSED@)
          @input.IMMEDIATE@
          (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
          @input.END_IMMEDIATE@
          (local.set $errors (i32.or (local.get $errors) (local.get $failed)))
          (call $append (local.get $array) (local.get $elements) (local.get $child) (local.get $bits) (local.get $tag))
          @input.CURSOR@
          (br_if $done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
          (call $cursor-consume (local.get $source) (i32.const 44))
          (br $item)
          @input.END_CURSOR@
          @input.NATIVE@
          (local.set $index (i32.add (local.get $index) (i32.const 1)))
          @input.END_NATIVE@
          @input.GRAPH@
          (if (local.get $dictionary)
            (then (local.set $index (i32.add (local.get $index) (i32.const 1))))
            (else (local.set $position (i32.add (local.get $position) (i32.const 1)))))
          @input.END_GRAPH@
          (br $head))))
    @input.CURSOR@
    (call $cursor-consume (local.get $source) (i32.const 93))
    @input.END_CURSOR@
    (i64.extend_i32_u (local.get $array)) (local.get $errors) (i32.const 0))

  (func $case (param $schema i32) (param $name i32) (result i32)
    (local $index i32) (local $case i32)
    (block $missing
      (loop $cases
        (br_if $missing (i32.ge_u (local.get $index) (i32.load offset=4 (local.get $schema))))
        (local.set $case (call $field (local.get $schema) (local.get $index)))
        (if (i32.eqz (call $string-compare (local.get $name) (i32.load (local.get $case))))
          (then (return (local.get $case))))
        (local.set $index (i32.add (local.get $index) (i32.const 1)))
        (br $cases)))
    (i32.const 0))

  (func $variant-object (param $shape i32) (param $name i32) (param $bits i64) (param $owner i32) (param $residue i32) (result i64)
    (local $object i32)
    (local.set $object (call $allocate (i32.const @variant.RETAINED_SIZE@) (local.get $shape)))
    (i32.store offset=@variant.TAG@ (local.get $object) (local.get $name))
    (i32.store offset=@variant.OWNER@ (local.get $object) (local.get $owner))
    (i64.store offset=@variant.VALUE@ (local.get $object) (local.get $bits))
    (i32.store offset=@variant.JSON@ (local.get $object) (local.get $residue))
    (i64.extend_i32_u (local.get $object)))

  (func $variant (param $schema i32) (param $source i32) (param $mode i32) (result i64 i32 i32)
    (local $metadata i32) (local $table i32) (local $case i32) (local $cached i32) (local $position i32)
    (local $child i32) (local $bits i64) (local $failed i32) (local $tag i32) (local $residue i32)
    (local $key i32) (local $saved i32) (local $plan i32) (local $input i32)
    (local.set $metadata (call $metadata (local.get $schema)))
    (local.set $table (i32.load offset=4 (local.get $metadata)))
    @input.CURSOR@
    ;; The final tag owns validation; only a payload decoded for that case is reusable.
    (block $close
      (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
      (loop $members
        (local.set $key (call $cursor-key (local.get $source) (local.get $table) (i32.const 2) (i32.const 0)))
        (if (i32.eqz (local.get $key))
          (then
            (local.set $tag (call $cursor-string (local.get $source)))
            (local.set $case (i32.const 0))
            (if (i32.eqz (call $cursor-failed (local.get $source)))
              (then (local.set $case (call $case (local.get $schema) (local.get $tag))))))
          (else
            (local.set $child (i32.const 0))
            (if (i32.eq (local.get $key) (i32.const 1))
              (then
                (local.set $position (call $cursor-seek (local.get $source) (i32.const -1)))
                (if (local.get $case) (then (local.set $child (i32.load offset=4 (local.get $case)))))))
            (if (local.get $child)
              (then
                (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 0) (i32.const 1))
                drop local.set $failed local.set $bits
                (local.set $cached (local.get $case)))
              (else
                (call $cursor-extra (local.get $source))
                (if (i32.eq (local.get $key) (i32.const 1))
                  (then (local.set $cached (i32.const 0)) (local.set $bits (i64.const 0)) (local.set $failed (i32.const 0))))))))
        (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
        (call $cursor-consume (local.get $source) (i32.const 44))
        (br $members)))
    (if (local.get $case)
      (then
        (local.set $child (i32.load offset=4 (local.get $case)))
        (if (local.get $child)
          (then
            (if (i32.ne (local.get $case) (local.get $cached))
              (then
                (if (local.get $position)
                  (then
                    (local.set $saved (call $cursor-seek (local.get $source) (local.get $position)))
                    (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 0) (i32.const 1))
                    drop local.set $failed local.set $bits
                    (drop (call $cursor-seek (local.get $source) (local.get $saved))))
                  (else
                    (call $missing (local.get $child) (i32.const 0))
                    drop local.set $failed local.set $bits)))))
          (else (local.set $bits (i64.const 0)) (local.set $failed (i32.const 0)))))
      (else (local.set $failed (i32.const 1))))
    (local.set $residue (call $cursor-graph (local.get $source)))
    (call $cursor-consume (local.get $source) (i32.const 125))
    @input.END_CURSOR@
    @input.IMMEDIATE@
    @input.NATIVE@
    (local.set $tag (i32.load (local.get $source)))
    @input.END_NATIVE@
    @input.GRAPH@
    (local.set $tag (call $graph-string (call $graph-member (local.get $source) (i32.load (local.get $table)) (i32.const 0))))
    (local.set $failed (call $status))
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
    @input.END_GRAPH@
    (local.set $case (call $case (local.get $schema) (local.get $tag)))
    (if (i32.eqz (local.get $case))
      (then (return (i64.const 0) (i32.const @descriptor.VARIANT_TAG@) (i32.const 0))))
    (local.set $child (i32.load offset=4 (local.get $case)))
    (if (local.get $child)
      (then
        (local.set $plan (local.get $mode))
        @input.NATIVE@
        (local.set $plan (i32.load (i32.add (local.get $mode) (i32.add (i32.const 8)
                (i32.mul (i32.div_u (i32.sub (i32.sub (local.get $case) (local.get $schema)) (i32.const 8)) (i32.const 12)) (i32.const 8))))))
        (call $load (i32.load offset=4 (local.get $plan)) (i32.add (local.get $source) (i32.const 8)))
        local.set $tag local.set $bits
        @input.END_NATIVE@
        @input.GRAPH@
        (local.set $bits (i64.extend_i32_u (call $graph-member (local.get $source) (i32.load offset=8 (local.get $table)) (i32.const 0))))
        (local.set $tag (i32.const 0))
        @input.END_GRAPH@
        (call $decode (local.get $child) (local.get $bits) (local.get $plan) (local.get $tag) (i32.const 1))
        drop local.set $failed local.set $bits
        (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))))
    @input.GRAPH@
    (local.set $residue (local.get $source))
    @input.END_GRAPH@
    @input.END_IMMEDIATE@
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
    (call $variant-object (i32.load (local.get $metadata)) (i32.load (local.get $case)) (local.get $bits)
      (select (i32.wrap_i64 (local.get $bits)) (i32.const 0) (i32.load offset=8 (local.get $case))) (local.get $residue))
    (i32.const 0) (i32.const 0))

  (func $decode (param $schema i32) (param $bits i64) (param $mode i32) (param $tag i32) (param $position i32)
    (result i64 i32 i32)
    (local $source i32) (local $kind i32) (local $flags i32) (local $null i32) (local $failed i32)
    (local $done i32) (local $first i32) (local $array i32) (local $open i32) (local $origin i32)
    (local $count i32) (local $index i32) (local $entry i32) (local $child i32) (local $child-kind i32) (local $byte i32) (local $matches i32)
    (local.set $source (i32.wrap_i64 (local.get $bits)))
    @input.GRAPH@
    (local.set $source (call $graph-data (local.get $source)))
    (local.set $bits (i64.extend_i32_u (local.get $source)))
    (local.set $tag (i32.const @numeric.OMITTED@))
    (if (local.get $source)
      (then (if (i32.or (i32.eqz (i32.load (local.get $source)))
          (i32.eq (i32.load (local.get $source)) (i32.const @kind.UNDEFINED@)))
        (then
          (local.set $source (i32.const 0))
          (local.set $tag (i32.const @numeric.UNDEFINED@))))))
    ;; A typed object already in the target layout is the result itself, as in JavaScript.
    (if (local.get $source)
      (then
        (local.set $origin (call $graph-origin (local.get $source) (local.get $schema)))
        (if (local.get $origin) (then (return (i64.extend_i32_u (local.get $origin)) (i32.const 0) (i32.const 0))))))
    @input.END_GRAPH@
    @input.NATIVE@
    (call $native (local.get $schema) (local.get $bits) (local.get $mode) (local.get $tag) (local.get $position))
    local.set $done local.set $tag local.set $failed local.set $bits
    (if (local.get $done) (then (return (local.get $bits) (local.get $failed) (local.get $tag))))
    @input.END_NATIVE@
    (local.set $flags (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@)))
    (local.set $schema (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@)))
    (local.set $kind (i32.load (local.get $schema)))
    @input.PARSED@
    (if (local.get $flags)
      (then
        (if (i32.and (i32.and (i32.eqz (local.get $mode)) (i32.eqz (local.get $source))) (i32.and (local.get $flags) (i32.const @descriptor.UNDEFINED_ALLOWED@)))
          (then (return (call $absent-bits (local.get $schema) (local.get $tag)) (i32.const 0) (local.get $tag))))
        @input.CURSOR@
        (local.set $null (i32.eq (call $cursor-byte (local.get $source)) (i32.const 110)))
        @input.END_CURSOR@
        @input.GRAPH@
        (local.set $null (call $graph-null (local.get $source)))
        @input.END_GRAPH@
        (if (i32.and (local.get $null) (i32.ne (i32.and (local.get $flags) (i32.const @descriptor.NULL_ALLOWED@)) (i32.const 0)))
          (then
            @input.CURSOR@
            (call $cursor-discard (local.get $source))
            @input.END_CURSOR@
            (return (call $absent-bits (local.get $schema) (i32.const @numeric.NULL@)) (i32.const 0) (i32.const @numeric.NULL@))))
    ))
    (if (i32.or (i32.le_u (local.get $kind) (i32.const @descriptor.STRING@))
        (i32.and (i32.ge_u (local.get $kind) (i32.const @descriptor.SIGNED_INT@)) (i32.le_u (local.get $kind) (i32.const @descriptor.JSON_NUMERIC@))))
      (then (return (call $scalar (local.get $kind) (local.get $source) (local.get $mode)))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VALUE_UNION@))
      (then
        (local.set $count (i32.load offset=4 (local.get $schema)))
        (local.set $entry (i32.add (local.get $schema) (i32.const 8)))
        (block $union-missing (loop $union-cases
          (br_if $union-missing (i32.ge_u (local.get $index) (local.get $count)))
          (local.set $child (i32.load offset=4 (local.get $entry)))
          @input.GRAPH@
          (local.set $matches (i32.eqz (call $string-compare (call $graph-type (local.get $source)) (i32.load (local.get $entry)))))
          @input.END_GRAPH@
          @input.CURSOR@
          (local.set $byte (call $cursor-byte (local.get $source)))
          (local.set $child-kind (i32.load (local.get $child)))
          (local.set $matches (i32.or
            (i32.or
              (i32.and (i32.eq (local.get $child-kind) (i32.const @descriptor.STRING@)) (i32.eq (local.get $byte) (i32.const 34)))
              (i32.and (i32.eq (local.get $child-kind) (i32.const @descriptor.RECORD@)) (i32.eq (local.get $byte) (i32.const 123))))
            (i32.or
              (i32.and (i32.eq (local.get $child-kind) (i32.const @descriptor.BOOLEAN@))
                (i32.or (i32.eq (local.get $byte) (i32.const 116)) (i32.eq (local.get $byte) (i32.const 102))))
              (i32.and (i32.eq (local.get $child-kind) (i32.const @descriptor.NUMBER@))
                (i32.or (i32.eq (local.get $byte) (i32.const 45))
                  (i32.and (i32.ge_u (local.get $byte) (i32.const 48)) (i32.le_u (local.get $byte) (i32.const 57))))))))
          @input.END_CURSOR@
          (if (local.get $matches)
            (then
              (call $decode (local.get $child) (local.get $bits) (local.get $mode) (local.get $tag) (local.get $position))
              drop local.set $failed local.set $bits
              (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
              (return (call $variant-object
                (i32.load (i32.add (local.get $schema) (i32.add (i32.const 8) (i32.mul (local.get $count) (i32.const 12)))))
                (i32.load (local.get $entry)) (local.get $bits)
                (select (i32.wrap_i64 (local.get $bits)) (i32.const 0) (i32.load offset=8 (local.get $entry)))
                (i32.const 0)) (i32.const 0) (i32.const 0))))
          (local.set $entry (i32.add (local.get $entry) (i32.const 12)))
          (local.set $index (i32.add (local.get $index) (i32.const 1)))
          (br $union-cases)))
        @input.CURSOR@
        (call $cursor-discard (local.get $source))
        @input.END_CURSOR@
        (return (i64.const 0) (i32.const 1) (i32.const 0))))
    (if (i32.ge_u (local.get $kind) (i32.const @descriptor.JSON_BIGINT@))
      (then (return (i64.const 0) (i32.const @descriptor.BRAND_MISMATCH@) (i32.const 0))))
    @input.END_PARSED@
    (local.set $array (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.ARRAY@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@))))
    (local.set $first (local.get $source))
    @input.CURSOR@
    (local.set $open (select (i32.const 91) (i32.const 123) (local.get $array)))
    (if (i32.ne (call $cursor-byte (local.get $source)) (local.get $open))
      (then (call $cursor-discard (local.get $source)) (return (i64.const 0) (i32.const 1) (i32.const 0))))
    (call $cursor-consume (local.get $source) (local.get $open))
    @input.END_CURSOR@
    @input.IMMEDIATE@
    @input.GRAPH@
    (local.set $source (call $graph-snapshot (local.get $source)))
    (if (local.get $array)
      (then (drop (call $graph-length (local.get $source))) (local.set $first (i32.const 0)))
      (else (call $graph-object (local.get $source))))
    (local.set $failed (call $status))
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed) (i32.const 0))))
    @input.END_GRAPH@
    @input.END_IMMEDIATE@
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.RECORD@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@)))
      (then (return (call $record (local.get $schema) (local.get $source) (local.get $mode) (local.get $first) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@))))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VARIANT@))
      (then (return (call $variant (local.get $schema) (local.get $source) (local.get $mode)))))
    (call $array (local.get $schema) (local.get $source) (local.get $mode) (local.get $first) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_DICTIONARY@))))

  (func (export "json_descriptor_@input.NAME@") (param $schema i32) (param $bits i64) (param $mode i32)
    (param $tag i32) (param $position i32) (param $out i32) (result i32)
    (local $failed i32)
    (call $decode (local.get $schema) (local.get $bits) (local.get $mode) (local.get $tag) (local.get $position))
    local.set $tag local.set $failed local.set $bits
    (if (i32.lt_s (local.get $failed) (i32.const 0))
      (then
        (local.set $failed (call $raise (call $exception (i32.const @exception.TYPE_ERROR@) (i32.const @exception.TAG_STRING@)
              (i64.extend_i32_u (i32.load (i32.add (local.get $out) (i32.sub (i32.const 12) (i32.mul (local.get $failed) (i32.const 4)))))))))))
    (i64.store (local.get $out) (local.get $bits))
    (i32.store offset=8 (local.get $out) (local.get $tag))
    (local.get $failed))
)
