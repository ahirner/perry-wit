;; Descriptor decoding is atomic: allocations do not collect, and the caller owns the safepoint.
;; Decode returns payload bits and a delayed failure/status.
;; Input sections are selected before parsing; mode carries the native-copy plan address.
(module
  (import "env" "memory" (memory 0))
  (import "__perry_helper" "perry_alloc_shaped" (func $allocate (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_absent_bits" (func $absent-bits (param i32 i32) (result i64)))
  @input.NATIVE@
  (import "__perry_helper" "perry_array_slot" (func $slot (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_field_present" (func $field-present (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_copy_value" (func $copy-value (param i32 i32 i64 i32) (result i32)))
  @input.END_NATIVE@
  (import "__perry_helper" "perry_status" (func $status (result i32)))
  (import "__perry_helper" "perry_exception_new" (func $exception (param i32 i32 i64) (result i32)))
  (import "__perry_helper" "perry_exception_raise" (func $raise (param i32) (result i32)))
  (import "__perry_helper" "perry_string_compare" (func $string-compare (param i32 i32) (result i32)))
  @input.PARSED@
  (import "__perry_helper" "perry_boxed_word" (func $member (param i32 i64) (result i64)))
  @input.GRAPH@
  (import "__perry_helper" "std_json_member" (func $candidate (param i32 i32 i32) (result i32)))
  @input.END_GRAPH@
  @input.CURSOR@
  (import "__perry_helper" "json_cursor_member" (func $candidate (param i32 i32 i32) (result i32)))
  @input.END_CURSOR@
  (import "__perry_helper" "perry_exception_implicit" (func $implicit (param i32) (result i32)))
  (import "__perry_helper" "perry_@input.TRIAL@_known" (func $known (param i32 i32 i32) (result i32)))
  (import "__perry_helper" "perry_@input.TRIAL@_checked" (func $checked (param i32 i32 i32 i32) (result i32)))
  (import "__perry_helper" "perry_json_mark" (func $mark (param i32) (result i32)))
  (import "__perry_helper" "perry_json_integer" (func $integer (param i32)))
  (import "__perry_helper" "perry_json_prefix" (func $prefix (param i32 i32 i32 i32)))
  (import "__perry_helper" "perry_@input.TRIAL@_finish" (func $finish (param i32)))
  @input.END_PARSED@
  @input.PROJECT@
  (import "__perry_helper" "perry_json_position" (func $position-schema (param i32 i32 i32 i32) (result i32)))
  (import "__perry_helper" "std_json_box" (func $box (param i64 i32) (result i32)))
  @input.END_PROJECT@
  (import "__perry_helper" "perry_array_new_typed" (func $array-new (param i32 i32) (result i32)))
  (import "__perry_helper" "perry_append_slot" (func $append (param i32 i32 i64)))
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
  (import "__perry_helper" "json_cursor_graph" (func $cursor-graph (param i32 i32) (result i32)))
  (import "__perry_helper" "json_cursor_extra" (func $cursor-extra (param i32 i32)))
  (import "__perry_helper" "json_cursor_record" (func $cursor-record (param i32 i32)))
  (import "__perry_helper" "json_cursor_seek" (func $cursor-seek (param i32 i32) (result i32)))
  (import "__perry_helper" "json_cursor_key" (func $cursor-key (param i32 i32 i32) (result i32)))

  (func $metadata (param $schema i32) (result i32)
    (i32.add (local.get $schema) (i32.add (i32.const 8) (i32.mul (i32.load offset=4 (local.get $schema)) (i32.const 12)))))

  (func $missing (param $schema i32) (param $omitted i32) (result i64 i32)
    (if (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@))
      (then
        (return (call $absent-bits (local.get $schema)
            (select (i32.const @descriptor.OMITTED_REF@) (i32.const @descriptor.UNDEFINED_REF@) (local.get $omitted)))
          (i32.eqz (i32.and (local.get $schema) (i32.const @descriptor.UNDEFINED_ALLOWED@))))))
    @input.PROJECT@
    (if (i32.load offset=4 (local.get $schema)) (then (return (i64.const 0) (i32.const 1))))
    @input.END_PROJECT@
    (i64.const 0) (i32.ne (i32.load (local.get $schema)) (i32.const @descriptor.JSON_VALUE@)))

  (func $record-new (param $schema i32) (param $flags i32) (result i32)
    (local $metadata i32) (local $object i32)
    (local.set $metadata (call $metadata (local.get $schema)))
    (local.set $object (call $allocate
        (i32.add (i32.load (local.get $metadata)) (select (i32.load offset=4 (local.get $schema)) (i32.const 0) (local.get $flags)))
        (i32.load offset=4 (local.get $metadata))))
    (i64.store (local.get $object) (i64.const 0))
    (local.get $object))

  @input.RANK@
  (func $nested (param $child i32) (param $bits i64) (param $mode i32) (param $key i32) (param $index i32) (result i64 i32)
    (local $start i32)
    (local.set $start (call $mark (local.get $mode)))
    (call $decode (local.get $child) (local.get $bits) (local.get $mode) (i32.const 0))
    (call $prefix (local.get $mode) (local.get $start) (local.get $key) (local.get $index)))
  @input.END_RANK@

  (func $field (param $schema i32) (param $index i32) (result i32)
    (i32.add (local.get $schema) (i32.add (i32.const @descriptor.FIELDS@) (i32.mul (local.get $index) (i32.const @descriptor.FIELD_SIZE@)))))

  (func $record (param $schema i32) (param $source i32) (param $mode i32) (param $first i32) (param $tuple i32)
    (result i64 i32)
    (local $count i32) (local $metadata i32) (local $table i32) (local $object i32) (local $errors i32)
    (local $index i32) (local $field i32) (local $child i32) (local $slot i32) (local $plan i32)
    (local $bits i64) (local $failed i32) (local $remaining i32)
    (local $input i32) (local $entry i32) (local $source-schema i32) (local $present i32)
    (local.set $count (i32.load offset=4 (local.get $schema)))
    @input.GRAPH@
    (if (local.get $tuple)
      (then (if (i32.ne (call $graph-length (local.get $source)) (local.get $count))
        (then (return (i64.const 0) (i32.const 1))))))
    @input.END_GRAPH@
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
        local.set $failed local.set $bits
        (i64.store (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits))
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
            (local.set $index (call $cursor-key (local.get $source) (local.get $table) (local.get $count)))
            (if (i32.lt_u (local.get $index) (local.get $count))
              (then
                (local.set $field (call $field (local.get $schema) (local.get $index)))
                (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
                (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 1))
                local.set $failed local.set $bits
                (i64.store (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits))
                (local.set $slot (i32.add (local.get $errors) (local.get $index)))
                (local.set $remaining (i32.add (i32.sub (local.get $remaining) (i32.load8_u (local.get $slot))) (local.get $failed)))
                (i32.store8 (local.get $slot) (local.get $failed)))
              (else (call $cursor-extra (local.get $source) (i32.const 0))))
            (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
            (call $cursor-consume (local.get $source) (i32.const 44))
            (br $members)))
        (call $cursor-record (local.get $source) (local.get $object))
        (call $cursor-consume (local.get $source) (i32.const 125))
        (return (i64.extend_i32_u (local.get $object)) (i32.ne (local.get $remaining) (i32.const 0)))))
    @input.END_CURSOR@
    (local.set $index (i32.const 0))
    (block $fields-done
      (loop $fields
        (br_if $fields-done (i32.ge_u (local.get $index) (local.get $count)))
        (local.set $field (call $field (local.get $schema) (local.get $index)))
        (local.set $child (i32.load offset=@descriptor.FIELD_SCHEMA@ (local.get $field)))
        (block $decoded (result i64 i32)
          @input.NATIVE@
          (local.set $entry (i32.add (local.get $mode) (i32.add (i32.const 8) (i32.mul (local.get $index) (i32.const 8)))))
          (local.set $plan (i32.load (local.get $entry)))
          (if (i32.eqz (local.get $plan)) (then (call $missing (local.get $child) (i32.const 1)) (br $decoded)))
          (call $decode (local.get $child) (i64.extend_i32_u (i32.add (local.get $source) (i32.load offset=4 (local.get $entry))))
            (local.get $plan)
            (select (i32.const @descriptor.COPY_ELEMENT@) (i32.const @descriptor.COPY_FIELD@) (local.get $tuple)))
          (br $decoded)
          @input.END_NATIVE@
          @input.CURSOR@
          (if (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93))
            (then (local.set $remaining (i32.const 1)) (br $fields-done)))
          (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 2))
          (if (i32.eq (call $cursor-byte (local.get $source)) (i32.const 44))
            (then (call $cursor-consume (local.get $source) (i32.const 44))))
          (br $decoded)
          @input.END_CURSOR@
          @input.GRAPH@
          (if (local.get $tuple)
            (then (local.set $input (call $graph-element (local.get $source) (local.get $first))))
            (else (local.set $input (call $graph-field (local.get $source) (i32.load (local.get $field))))))
          (call $@input.CHILD@ (local.get $child) (i64.extend_i32_u (local.get $input)) (local.get $mode)
            @input.RANK@ (select (i32.const 0) (i32.load (local.get $field)) (local.get $tuple)) @input.END_RANK@ (local.get $index))
          (br $decoded)
          @input.END_GRAPH@
          (i64.const 0) (i32.const 0))
        local.set $failed local.set $bits
        @input.IMMEDIATE@
        (if (local.get $failed)
          (then (return (i64.const 0) (local.get $failed))))
        @input.END_IMMEDIATE@
        (local.set $remaining (i32.or (local.get $remaining) (local.get $failed)))
        (i64.store (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field))) (local.get $bits))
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
        (local.set $remaining (i32.const 1))
        (call $cursor-discard (local.get $source))
        (br_if $tail-done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
        (call $cursor-consume (local.get $source) (i32.const 44))
        (br $tail)))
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
                (local.set $present (call $field-present (local.get $child)
                  (i32.add (local.get $object) (i32.load offset=@descriptor.FIELD_OFFSET@ (local.get $field)))))
                (call $record-field (local.get $object) (local.get $table) (local.get $count) (i32.load (local.get $field)) (local.get $present))))
            (local.set $index (i32.add (local.get $index) (i32.const 1)))
            (br $order)))))
    @input.END_NATIVE@
    @input.PARSED@
    @input.GRAPH@
    (if (i32.eqz (local.get $tuple))
      (then (call $record-retain (local.get $object) (local.get $source) (local.get $table) (local.get $count))))
    @input.END_GRAPH@
    @input.END_PARSED@
    (i64.extend_i32_u (local.get $object)) (local.get $remaining))

  @input.GRAPH@
  (func (export "json_array_append") (param $array i32) (param $schema i32) (param $value i32) (result i32)
    (local $bits i64) (local $failed i32)
    (call $decode (i32.load offset=4 (local.get $schema)) (i64.extend_i32_u (local.get $value)) (i32.const 0) (i32.const 0))
    local.set $failed local.set $bits
    (if (i32.eqz (local.get $failed))
      (then (call $append (local.get $array) (i32.load offset=8 (local.get $schema)) (local.get $bits))))
    (local.get $failed))
  @input.END_GRAPH@

  (func $array (param $schema i32) (param $source i32) (param $mode i32) (param $first i32) (param $dictionary i32)
    (result i64 i32)
    (local $child i32) (local $elements i32) (local $array i32) (local $keys i32) (local $index i32)
    (local $plan i32)
    (local $slot i32) (local $key i32) (local $object i32) (local $value-schema i32)
    (local $bits i64) (local $failed i32) (local $errors i32) (local $length i32)
    (local $position i32) (local $count i32)
    (local.set $child (i32.load offset=4 (local.get $schema)))
    (local.set $elements (i32.load offset=8 (local.get $schema)))
    (local.set $array (call $array-new (i32.const 0) (local.get $elements)))
    @input.NATIVE@
    (local.set $plan (i32.load offset=8 (local.get $mode)))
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
          @input.PROJECT@
          (local.set $length (i32.load offset=@array.LEN@ (local.get $array)))
          (local.set $child (call $position-schema (local.get $schema) (local.get $length) (local.get $count) (i32.const 0)))
          (if (i32.eqz (local.get $child))
            (then
              @input.CURSOR@
              (call $cursor-discard (local.get $source))
              (local.set $errors (i32.const 1))
              (br_if $done (i32.eq (call $cursor-byte (local.get $source)) (i32.const 93)))
              (call $cursor-consume (local.get $source) (i32.const 44))
              (br $item)
              @input.END_CURSOR@
              @input.GRAPH@
              (return (i64.const 0) (i32.const 1))
              @input.END_GRAPH@))
          @input.END_PROJECT@
          (block $read
            @input.NATIVE@
            (local.set $slot (call $slot (local.get $source) (local.get $index)))
            (call $decode (local.get $child) (i64.extend_i32_u (local.get $slot)) (local.get $plan) (i32.const @descriptor.COPY_ELEMENT@))
            local.set $failed local.set $bits
            (br $read)
            @input.END_NATIVE@
            @input.GRAPH@
            (if (local.get $dictionary)
              (then
                (local.set $key (i32.load (i32.add (i32.load offset=@array.DATA@ (local.get $keys)) (i32.mul (local.get $index) (i32.const 8)))))
                (call $@input.CHILD@ (local.get $value-schema) (i64.extend_i32_u (call $graph-field (local.get $source) (local.get $key)))
                  (local.get $mode) @input.RANK@ (local.get $key) @input.END_RANK@ (i32.const 0))
                local.set $failed local.set $bits
                (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
                (local.set $object (call $record-new (local.get $child) (i32.const 0)))
                (i64.store offset=@record.HEADER@ (local.get $object) (i64.extend_i32_u (local.get $key)))
                (i64.store (i32.add (local.get $object) (i32.load offset=@descriptor.DICTIONARY_VALUE_OFFSET@ (local.get $child))) (local.get $bits))
                (local.set $bits (i64.extend_i32_u (local.get $object)))
                (br $read)))
            ;; A snapshot marks holes `ABSENT`; the decoded array keeps them as holes.
            (if (i32.eqz (i32.load (local.get $index)))
              (then
                @input.PROJECT@
                (if (i32.eqz (call $position-schema (local.get $schema) (local.get $length) (local.get $count) (i32.const 1)))
                  (then (return (i64.const 0) (i32.const 1))))
                @input.END_PROJECT@
                (call $array-hole (local.get $array) (i32.load offset=@array.LEN@ (local.get $array)) (local.get $elements))
                (local.set $position (i32.add (local.get $position) (i32.const 1)))
                (br $head)))
            @input.END_GRAPH@
            @input.PARSED@
            (call $@input.CHILD@ (local.get $child) (i64.extend_i32_u (local.get $index))
              (local.get $mode) @input.RANK@ (i32.const 0) @input.END_RANK@ (local.get $position))
            local.set $failed local.set $bits
            @input.END_PARSED@)
          @input.IMMEDIATE@
          (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
          @input.END_IMMEDIATE@
          (local.set $errors (i32.or (local.get $errors) (local.get $failed)))
          (call $append (local.get $array) (local.get $elements) (local.get $bits))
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
    @input.PROJECT@
    (if (i32.eqz (call $position-schema (local.get $schema) (i32.load offset=@array.LEN@ (local.get $array)) (local.get $count) (i32.const 2)))
      (then (local.set $errors (i32.const 1))))
    @input.END_PROJECT@
    (i64.extend_i32_u (local.get $array)) (local.get $errors))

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

  @input.CURSOR@
  (func $payload (param $case i32) (param $table i32) (param $source i32) (param $mode i32) (result i64 i32)
    (local $child i32)
    (local.set $child (i32.load offset=4 (local.get $case)))
    (if (local.get $child)
      (then (return (call $decode (local.get $child) (i64.extend_i32_u (local.get $source)) (local.get $mode) (i32.const 1)))))
    (call $cursor-extra (local.get $source) (local.get $table))
    (i64.const 0) (i32.const 0))
  @input.END_CURSOR@

  (func $variant (param $schema i32) (param $source i32) (param $mode i32) (result i64 i32)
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
        (local.set $key (call $cursor-key (local.get $source) (local.get $table) (i32.const 2)))
        (if (i32.eqz (local.get $key))
          (then
            (local.set $tag (call $cursor-string (local.get $source)))
            (local.set $case (i32.const 0))
            (if (i32.eqz (call $cursor-failed (local.get $source)))
              (then (local.set $case (call $case (local.get $schema) (local.get $tag))))))
          (else
            (if (i32.eq (local.get $key) (i32.const 1))
              (then
                (local.set $position (call $cursor-seek (local.get $source) (i32.const -1)))
                (local.set $cached (local.get $case))
                (if (local.get $case)
                  (then
                    (call $payload (local.get $case) (local.get $table) (local.get $source) (local.get $mode))
                    local.set $failed local.set $bits)
                  (else (call $cursor-discard (local.get $source)))))
              (else (call $cursor-extra (local.get $source) (i32.const 0))))))
        (br_if $close (i32.eq (call $cursor-byte (local.get $source)) (i32.const 125)))
        (call $cursor-consume (local.get $source) (i32.const 44))
        (br $members)))
    (if (i32.eqz (local.get $case))
      (then (local.set $failed (i32.const 1)))
      (else
        (if (i32.ne (local.get $cached) (local.get $case))
          (then
            (if (local.get $position)
              (then
                (local.set $saved (call $cursor-seek (local.get $source) (local.get $position)))
                (call $payload (local.get $case) (local.get $table) (local.get $source) (local.get $mode))
                local.set $failed local.set $bits
                (drop (call $cursor-seek (local.get $source) (local.get $saved))))
              (else
                (local.set $child (i32.load offset=4 (local.get $case)))
                (if (local.get $child) (then
                  (call $missing (local.get $child) (i32.const 0))
                  local.set $failed local.set $bits))))))))
    (local.set $residue (call $cursor-graph (local.get $source) (local.get $table)))
    (call $cursor-consume (local.get $source) (i32.const 125))
    @input.END_CURSOR@
    @input.IMMEDIATE@
    @input.NATIVE@
    (local.set $tag (i32.load (local.get $source)))
    @input.END_NATIVE@
    @input.GRAPH@
    (local.set $tag (call $graph-string (call $graph-member (local.get $source) (i32.load (local.get $table)) (i32.const 0))))
    (local.set $failed (call $status))
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
    @input.END_GRAPH@
    (local.set $case (call $case (local.get $schema) (local.get $tag)))
    (if (i32.eqz (local.get $case))
      (then (return (i64.const 0) (i32.const @descriptor.VARIANT_TAG@))))
    (local.set $child (i32.load offset=4 (local.get $case)))
    (if (local.get $child)
      (then
        (local.set $plan (local.get $mode))
        @input.NATIVE@
        (local.set $plan (i32.load (i32.add (local.get $mode) (i32.add (i32.const 8)
                (i32.mul (i32.div_u (i32.sub (i32.sub (local.get $case) (local.get $schema)) (i32.const 8)) (i32.const 12)) (i32.const 8))))))
        (local.set $bits (i64.extend_i32_u (i32.add (local.get $source) (i32.const @variant.VALUE@))))
        @input.END_NATIVE@
        @input.GRAPH@
        (local.set $bits (i64.extend_i32_u (call $graph-member (local.get $source) (i32.load offset=8 (local.get $table)) (i32.const 0))))
        @input.END_GRAPH@
        (call $@input.CHILD@ (local.get $child) (local.get $bits) (local.get $plan)
          @input.RANK@ (i32.load offset=8 (local.get $table)) @input.END_RANK@ (i32.const @descriptor.COPY_FIELD@))
        local.set $failed local.set $bits
        (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))))
    @input.GRAPH@
    (local.set $residue (local.get $source))
    @input.END_GRAPH@
    @input.END_IMMEDIATE@
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
    (call $variant-object (i32.load (local.get $metadata)) (i32.load (local.get $case)) (local.get $bits)
      (select (i32.wrap_i64 (local.get $bits)) (i32.const 0) (i32.load offset=8 (local.get $case))) (local.get $residue))
    (i32.const 0))

  (func $decode (param $schema i32) (param $bits i64) (param $mode i32) (param $position i32)
    (result i64 i32)
    (local $source i32) (local $kind i32) (local $flags i32) (local $null i32) (local $failed i32) (local $absent i32)
    (local $result i32) (local $first i32) (local $array i32) (local $open i32) (local $origin i32)
    (local $count i32) (local $index i32) (local $entry i32) (local $child i32) (local $choice i32) (local $payload i64)
    (local.set $source (i32.wrap_i64 (local.get $bits)))
    @input.GRAPH@
    (local.set $source (call $graph-data (local.get $source)))
    (local.set $bits (i64.extend_i32_u (local.get $source)))
    (local.set $absent (select (i32.const @descriptor.OMITTED_REF@) (i32.const @descriptor.UNDEFINED_REF@) (local.get $position)))
    (if (local.get $source)
      (then (if (i32.or (i32.eqz (i32.load (local.get $source)))
          (i32.eq (i32.load (local.get $source)) (i32.const @kind.UNDEFINED@)))
        (then
          (local.set $source (i32.const 0))
          (local.set $absent (i32.const @descriptor.UNDEFINED_REF@))))))
    ;; A typed object already in the target layout is the result itself, as in JavaScript.
    (if (local.get $source)
      (then
        (local.set $origin (call $graph-origin (local.get $source) (local.get $schema)))
        (if (local.get $origin) (then (return (i64.extend_i32_u (local.get $origin)) (i32.const 0))))))
    @input.END_GRAPH@
    @input.NATIVE@
    ;; The root arrives in registers. Children use slot addresses. A hole has no slot.
    (local.set $result (i32.load (local.get $mode)))
    (local.set $failed (call $copy-value (local.get $schema) (local.get $mode) (local.get $bits) (local.get $position)))
    (if (i32.ne (local.get $failed) (i32.const @descriptor.COPY_CHILDREN@))
      (then (return (i64.load (local.get $result)) (local.get $failed))))
    (local.set $source (i32.load (local.get $result)))
    @input.END_NATIVE@
    (local.set $flags (i32.and (local.get $schema) (i32.const @descriptor.ABSENCE_MASK@)))
    (local.set $schema (i32.and (local.get $schema) (i32.const @descriptor.SCHEMA_MASK@)))
    (local.set $kind (i32.load (local.get $schema)))
    @input.PARSED@
    (if (local.get $flags)
      (then
        (if (i32.and (i32.eqz (local.get $source)) (i32.and (local.get $flags) (i32.const @descriptor.UNDEFINED_ALLOWED@)))
          (then (return (call $absent-bits (local.get $schema) (local.get $absent)) (i32.const 0))))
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
            (return (call $absent-bits (local.get $schema) (i32.const @descriptor.NULL_REF@)) (i32.const 0))))
    ))
    @input.PROJECT@
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VALUE@))
      (then
        (local.set $child (i32.load offset=4 (local.get $schema)))
        (if (local.get $child)
          (then
            (call $decode (local.get $child) (local.get $bits) (local.get $mode) (local.get $position))
            local.set $failed local.set $bits
            (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
            (return (i64.extend_i32_u (call $box (local.get $bits) (local.get $child))) (i32.const 0))
            ))))
    @input.END_PROJECT@
    (block $aggregate
      (block $scalar (result i64)
        (block $value (block $string (block $boolean
        (block $unsigned (block $signed (block $number
          (block $invalid (br_table @descriptor.DECODERS@ $invalid (local.get $kind)))
          (return (i64.const 0) (i32.const @descriptor.TYPE_MISMATCH@)))
          (br $scalar (i64.reinterpret_f64 (call $@input.MODE@-number (local.get $source)))))
          @input.RANK@
          (call $integer (local.get $mode))
          @input.END_RANK@
          (br $scalar (call $@input.MODE@-i64 (local.get $source))))
          @input.RANK@
          (call $integer (local.get $mode))
          @input.END_RANK@
          (br $scalar (call $@input.MODE@-u64 (local.get $source))))
          (br $scalar (i64.extend_i32_u (call $@input.MODE@-bool (local.get $source)))))
          (br $scalar (i64.extend_i32_u (call $@input.MODE@-string (local.get $source)))))
        @input.CURSOR@
        (i64.extend_i32_u (call $cursor-value (local.get $source))))
      (local.set $failed (call $cursor-failed (local.get $source)))
        @input.END_CURSOR@
        @input.GRAPH@
        (i64.extend_i32_u (local.get $source)))
      (local.set $failed (call $status))
        @input.END_GRAPH@
      local.set $payload
      @input.PROJECT@
      (if (i32.and (i32.eqz (local.get $failed)) (i32.eq (local.get $kind) (i32.const @descriptor.STRING@)))
        (then
          (local.set $entry (i32.load offset=4 (local.get $schema)))
          (if (local.get $entry)
            (then (local.set $failed (i32.ne (call $string-compare (i32.wrap_i64 (local.get $payload)) (local.get $entry)) (i32.const 0)))))))
      @input.END_PROJECT@
      (return (local.get $payload) (local.get $failed)))
    (local.set $choice (i32.eq (local.get $kind) (i32.const @descriptor.JSON_CHOICE@)))
    (if (i32.or (local.get $choice) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VALUE_UNION@)))
      (then
        (local.set $count (i32.load offset=4 (local.get $schema)))
        @input.TRIALS@
        (if (local.get $choice)
          (then
            (local.set $entry (call $known (local.get $mode) (local.get $schema) (local.get $source)))
            (if (i32.ne (local.get $entry) (i32.const -1)) (then (return (i64.extend_i32_u (local.get $entry)) (i32.eqz (local.get $entry)))))))
        @input.END_TRIALS@
        (block $union-end (loop $union-cases
          (local.set $index (call $candidate (local.get $schema) (local.get $source) (local.get $index)))
          (br_if $union-end (i32.ge_u (local.get $index) (local.get $count)))
          (local.set $entry (i32.add (local.get $schema) (i32.shl (local.get $index) (i32.const 3))))
          (call $decode (i32.load offset=12 (local.get $entry)) (local.get $bits) (local.get $mode) (local.get $position))
          local.set $failed local.set $payload
          @input.TRIALS@
          (if (local.get $choice)
            (then
              (if (local.get $failed) (then
                (if (i32.gt_s (local.get $failed) (i32.const @exception.TYPE_ERROR@))
                  (then (return (i64.const 0) (local.get $failed))))
                (drop (call $implicit (local.get $failed)))
                (local.set $payload (i64.const -1))))
              (local.set $entry (call $checked (local.get $mode) (local.get $schema) (local.get $source) (i32.wrap_i64 (local.get $payload))))
              (if (i32.ne (local.get $entry) (i32.const -1))
                (then (return (i64.extend_i32_u (local.get $entry)) (i32.const 0))))
              (local.set $index (i32.add (local.get $index) (i32.const 1)))
              (br $union-cases)))
          @input.END_TRIALS@
          @input.CURSOR@
          (if (local.get $choice) (then (return (local.get $payload) (local.get $failed))))
          @input.END_CURSOR@
          (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
          (return (call $member (i32.load offset=8 (local.get $entry)) (local.get $payload)) (i32.const 0))))
        @input.TRIALS@
        (if (local.get $choice)
          (then
            (local.set $entry (call $checked (local.get $mode) (local.get $schema) (local.get $source) (i32.const 0)))
            (return (i64.extend_i32_u (local.get $entry)) (i32.eqz (local.get $entry)))))
        @input.END_TRIALS@
        @input.CURSOR@
        (call $cursor-discard (local.get $source))
        @input.END_CURSOR@
        (return (i64.const 0) (i32.const 1))))
    @input.END_PARSED@
    (local.set $array (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.ARRAY@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@))))
    (local.set $first (local.get $source))
    @input.CURSOR@
    (local.set $open (select (i32.const 91) (i32.const 123) (local.get $array)))
    (if (i32.ne (call $cursor-byte (local.get $source)) (local.get $open))
      (then (call $cursor-discard (local.get $source)) (return (i64.const 0) (i32.const 1))))
    (call $cursor-consume (local.get $source) (local.get $open))
    @input.END_CURSOR@
    @input.IMMEDIATE@
    @input.GRAPH@
    (local.set $source (call $graph-snapshot (local.get $source)))
    (if (local.get $array)
      (then (drop (call $graph-length (local.get $source))) (local.set $first (i32.const 0)))
      (else (call $graph-object (local.get $source))))
    (local.set $failed (call $status))
    (if (local.get $failed) (then (return (i64.const 0) (local.get $failed))))
    @input.END_GRAPH@
    @input.END_IMMEDIATE@
    (if (i32.or (i32.eq (local.get $kind) (i32.const @descriptor.RECORD@)) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@)))
      (then (return (call $record (local.get $schema) (local.get $source) (local.get $mode) (local.get $first) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_TUPLE@))))))
    (if (i32.eq (local.get $kind) (i32.const @descriptor.JSON_VARIANT@))
      (then (return (call $variant (local.get $schema) (local.get $source) (local.get $mode)))))
    (call $array (local.get $schema) (local.get $source) (local.get $mode) (local.get $first) (i32.eq (local.get $kind) (i32.const @descriptor.JSON_DICTIONARY@))))

  (func (export "json_descriptor_@input.NAME@") (param $schema i32) (param $bits i64) (param $mode i32)
    (param $position i32) (param $out i32) (result i32)
    (local $failed i32)
    @input.TRIALS@
    (i64.store (local.get $out) (i64.const 0))
    (local.set $mode (local.get $out))
    @input.END_TRIALS@
    (call $decode (local.get $schema) (local.get $bits) (local.get $mode) (local.get $position))
    local.set $failed local.set $bits
    @input.TRIALS@
    (call $finish (local.get $mode))
    @input.END_TRIALS@
    (if (i32.lt_s (local.get $failed) (i32.const 0))
      (then
        (local.set $failed (call $raise (call $exception (i32.const @exception.TYPE_ERROR@) (i32.const @exception.TAG_STRING@)
              (i64.extend_i32_u (i32.load (i32.add (local.get $out) (i32.sub (i32.const @array.SLOT@) (i32.mul (i32.add (local.get $failed) (i32.const 1)) (i32.const 4)))))))))))
    (i64.store (local.get $out) (local.get $bits))
    (local.get $failed))
)
