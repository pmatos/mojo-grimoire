# Feature: structs that say how they are hashed

A feature of the rule loop (#2056)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
`__hash__` that a struct declares, structs as keys of a `Dict` and elements of
a `Set`, and structs that are hashers themselves. The order of entries and the
hash of the library's own types are in [dict](../dict/README.md).

In one sentence: a value feeds its parts to a hasher one by one, in the order
of the fields unless its own `__hash__` says otherwise, and `hash(x)` is what
the hasher gives at the end.

## Rule

### `__hash__`

1. **`def __hash__(self, mut h: Some[Hasher])`** or `[H: Hasher](self, mut h:
   H)`, with `Hasher` imported (`hr_noimport`: `unknownVariable`). In its body
   `h` is given parts with `x.__hash__(h)` or `h.update(…)`, by itself, through
   a reference or in a helper (`hb_values`, `hb_ref`, `hb_helper*`), and it may
   be given none (`hb_nothing`).
2. **`h.update` takes bytes**, `s.as_bytes()` (`hb_bytes`). A value is
   `typeMismatch` (`hb_update_field`). An integer literal has no
   `__hash__` (`hh_own`).
3. **Without an own `__hash__` the fields are fed in order** (`hc_seq`,
   `ho_struct`, `kg_nested`). A struct without fields feeds nothing
   (`hc_empty_struct`). A field that cannot be hashed is an error only
   where the struct is hashed (`hc_bad_field*`).
4. **One that does not fit is beside the default**, by the rule for defaults in
   [writing](../writing/README.md) (`hc_overload*`, `hr_old`, `hr_raises`,
   `hr_mutself`). A trait that inherits `Hashable` and has a `__hash__` of its
   own clashes with the default (`hc_trait_default`: `traitConformance`).

### What a hasher is given

5. A number or a truth value gives `_update_with_simd` its value, a
   floating-point number its bits; a String gives `update` its bytes; a
   collection and a tuple give their elements; an `Optional` 1 and the value,
   or 0; a `Set` one number, the exclusive or of its elements' hashes
   (`ho_values`, `ho_colls`, `ho_set`, `ho_struct_field`).

### Structs as keys

6. The key of a `Dict[K, V]` and the element of a `Set[K]` need `Movable`,
   `Hashable` and `Equatable`, which `KeyElement` names (`ky_noncopy`); without
   one the type is `typeMismatch` (`ky_nohash_direct`, `ky_noeq_*`). A literal
   copies its keys into the table (`ky_literal`), so it needs `Copyable` too,
   and is `noMatchingInit` without one of them (`kg_nohash`, `kg_noeq`,
   `kg_keyel`). The error for a missing key names its type alone, so the key
   need not be `Writable` (`kg_missing_*`).
7. A search hashes the key once and calls `__eq__` only for entries whose hash
   agrees in the bits that the table keeps (`ky_calls`). Changing the variable
   that a key was copied from leaves the key as it was (`ky_field_mut`).

### Own hashers

8. **`Hasher` asks for three methods**: `_update_with_simd(mut self, value:
   SIMD[_, _])`, `update(mut self, value: ImmSpan[Byte, _])` and `finish(self)
   -> UInt64`. One that is missing, or that does not fit as `finish(var self)`,
   is `traitConformance` (`hh_missing`, `ho_missing_*`, `hh_own_var`).
9. An own hasher works in `x.__hash__(h)` (`ho_values`, `ho_no_default`), in
   `hash[HasherType=H](x)`, which makes the hasher itself, so that it must be
   `Defaultable` and named (`ho_fn`; `ho_fn_pos`, `arityMismatch`), and in the type
   `Dict[K, V, DefaultHashBuilder[H]]` (`ho_dict_literal`; `hh_dict_h`,
   `typeMismatch` for a hasher in place of its builder).
