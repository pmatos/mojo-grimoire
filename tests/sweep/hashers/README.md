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
2. **`h.update` takes bytes**, a view such as `s.as_bytes()` or a part of one,
   and the bytes of a text do what its `__hash__` does (`hb_bytes`, `up_1`,
   `up_2`, `up_7`). A list literal of bytes is taken as a view of them (`up_4`
   to `up_6`). Any other value is `typeMismatch` (`hb_update_field`, `up_3`,
   `up_9`, `up_12` to `up_14`). An integer literal has no `__hash__` (`hh_own`,
   `dh_7`).
   The one parameter of the `__hash__` of a library's type is `hasher`. No
   argument is `arityMismatch`, a place that is no hasher `typeMismatch`, and
   a list of values that have no hash `violatedConstraint` (`hn_*`). `hash` of such a
   list is `typeMismatch` (`hn_l20`).
3. **Without an own `__hash__` the fields are fed in order** (`hc_seq`,
   `ho_struct`, `kg_nested`). A struct without fields feeds nothing
   (`hc_empty_struct`). A field that cannot be hashed is an error only
   where the struct is hashed, by itself, as a part or as a key, in a function
   that the program runs (`hc_bad_field*`, `fd_5`, `fd_8`, `fd_10`, `fd_16`;
   `fd_12`, a literal of a dictionary, asks for `Equatable` first).
4. **One that does not fit is beside the default**, by the rule for defaults in
   [writing](../writing/README.md) (`hc_overload*`, `hr_old`, `hr_raises`,
   `hr_mutself`, `bd_1` to `bd_12`), and `hash(x)` always runs the one that
   fits (`bd_15`, `bd_16`). One with `mut h: DefaultHasher` does not fit, and a
   direct call with such a hasher runs it (`bd_13`). A trait that inherits `Hashable` and has a `__hash__` of its
   own clashes with the default (`hc_trait_default`: `traitConformance`).

### What a hasher is given

5. A number or a truth value gives `_update_with_simd` its value, a
   floating-point number its bits; a String gives `update` its bytes; a
   collection and a tuple give their elements; an `Optional` 1 and the value,
   or 0; a `Set` one number, the exclusive or of its elements' hashes
   (`ho_values`, `ho_colls`, `ho_set`, `ho_struct_field`).
   A `Dict` gives one number too, the exclusive or of a number for each entry,
   which no order changes (`hd_2`, `hd_8`). An entry gives its key and then its value
   to a new hasher of the default kind, also when the dictionary goes to another
   hasher, and `h` is what that one ends with. The number of the entry is
   `((h ^ (h << 16)) ^ 89869747) * 3644798167` in 64 bits (`hd_1`, `hd_3`, `a7_*`). An
   empty one gives 0 (`hd_4`). The entries give their parts in the order in which they
   were added, as those of a `Set` do (`o3_dict_order_calls`, `a6_set_order`).
   A dictionary whose values have no hash has none (`hd_6`), nor has a `Counter`
   or the dictionary of `**kwargs` (`o3_counter`, `o3_stringdict`).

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

### The library's hasher

8. **`DefaultHasher`** of `std.hash` is the hasher that `hash(x)` uses. A new
   one, `DefaultHasher()`, takes values by `x.__hash__(h)`, bytes by
   `h.update(b)` and a number by `h._update_with_simd(n)`, and `h.finish()`
   gives the hash (`hh_default`, `hh_ahasher`, `dh_1` to `dh_8`). `finish` only
   reads it, so `h^.finish()` is the same. It cannot be
   copied (`dh_4`, `dh_5`). `hash[HasherType=DefaultHasher](x)` is
   `hash(x)`, and so is `hash[DefaultHasher](x)` (`dh_10`, `dh_11`).

### Own hashers

9. **`Hasher` asks for three methods**: `_update_with_simd(mut self, value:
   SIMD[_, _])`, `update(mut self, value: ImmSpan[Byte, _])` and `finish(self)
   -> UInt64`. One that is missing, or that does not fit as `finish(var self)`,
   is `traitConformance` (`hh_missing`, `ho_missing_*`, `hh_own_var`,
   `oh_wrong_simd`, `oh_scalar_simd`, `oh_dtype_simd`, `oh_finish_int`). A method that only reads `self` fits
   (`oh_read_simd`).
10. **What it is given.** An integer or a `Bool` runs `_update_with_simd` with a value
    of its type. A floating-point number that is hashed gives the unsigned integer
    of its bits, 0 for both zeros (`oh_floats`, `oh2_floats`); one that a program
    passes to `_update_with_simd` itself stays what it is (`oh_direct`,
    `oh2_neg_direct`). A text runs `update` once, an empty one too. A vector runs
    `_update_with_simd` once with all its lanes, each of which follows the same rule
    (`oh_vector*`, `vh_*`).
11. An own hasher works in `x.__hash__(h)` (`ho_values`, `ho_no_default`), in
    `hash[HasherType=H](x)` and `hash[H](x)`, and in the type
    `Dict[K, V, DefaultHashBuilder[H]]` (`ho_dict_literal`; `hh_dict_h`,
    `typeMismatch` for a hasher in place of its builder). `hash` makes the hasher
    itself, feeds it, calls `finish` and destroys it (`oh2_deaths`), so it must be
    `Defaultable`, a `Hasher` and `Deinitable` (`oh2_nodefault_fn`,
    `oh2_nothasher_fn`: `typeMismatch`). Two types in the brackets are
    `arityMismatch` (`ho_fn_pos`).

### Dictionaries in generic code

12. **Methods that may destroy an entry** need a key and a value that are `Deinitable`.
    In a function with a type parameter that lacks this bound, `d[k] = v`, `pop`,
    `update`, `setdefault`, `|`, `|=` and `clear` are `unprovenConstraint` (`dg_*`), and
    so are `add` and `clear` of a `Set` (`b2_setadd`, `b2_clear`). For a type that is
    not `Deinitable` they are `violatedConstraint` (`b2_conc*`). Reading, searching,
    comparing and hashing need nothing more.

### Calls of a library type's `__hash__`

13. `xs.__hash__(h)` takes one argument, `hasher`, by position or by name
    (`lh1`, `lh9`, `li7`, `li11`). The errors come in this order: a missing or an unexpected
    argument (`arityMismatch`: `lh5`, `lh8`, `lh10`, `li1`, `li12`), a hasher that cannot change, such as a new
    value (`immutablePlace`: `lh6`, `lh7`, `li2`, `li3`), one that is no hasher
    (`typeMismatch`: `lh21`, `li6`, `li27`), and a part without a hash (`violatedConstraint`: `lh4`, `li13` to
    `li18`, and `unprovenConstraint` for a type parameter: `lh20`, `li20`).
14. A view gives the number of its elements first and then the elements, so its hash is not that
    of the list (`lj1` to `lj8`, `lj14`). A view of a text gives its bytes alone (`lj9`).

### Tables with a hasher of the program

15. **`DefaultHashBuilder[H]`** is a value that makes hashers: `b.build_hasher()` is a new `H()`, and
    `b.hash(x)` the hash of `x` by one. As the last parameter of `Dict`, `Set` or `Counter` it
    hashes the keys, each with a new hasher: `H()`, `key.__hash__(h)`, `h.finish()`, and then `h` is
    destroyed (`db_deaths`). That happens at the same operations, and as often, as with the library's
    hasher (`dc_many_loud`, `dc_dict_ops_order`). A copy, `==`, an `update` from a table of the same type,
    `popitem` and the `pop` of a set hash nothing.
16. `DefaultHashBuilder[DefaultHasher]` is the default, so `Dict[K, V, DefaultHashBuilder[DefaultHasher]]`
    is `Dict[K, V]` (`db_dict_same`). Tables with two hashers have two types and do not
    convert (`dd_dict_types_differ*`). `H` must be `Defaultable`, a `Hasher` and `Deinitable`
    (`db_builder_nohasher`, `db_nodefault`).
17. The hash of a dictionary gives each entry, key and then value, to a new hasher of the dictionary's own type and
    mixes the numbers as always (`dd_hash_dict_*`). The hash of a set uses the library's hasher
    whatever its own is (`dd_hash_set_*`).

### Parts without a hash

18. A dictionary conforms to `Hashable` when its values do, also when they cannot be copied. Its hash goes
    through the entries, so there it is `violatedConstraint` (`part_i5`, `part_i12`, `part_i14`).
19. A struct that conforms to `Hashable` may have a field whose type has no hash, also a type of the library such as
    `Dict[Int, X]`. Only a program that hashes a value of it is wrong, `violatedConstraint` (`part_o*`).
    For a generic struct this is asked of each type that the program gives (`part_o11`, `part_o12`, `part_g*`).
20. `Hasher` that a file imports is a name like any trait: a type of a parameter that nothing can be
    given, a value that cannot be printed, and a trait to ask for in `conforms_to` (`trait_type_*`).

## In the model

The model agrees with 539 of the 563 probes and [behind.json](behind.json) lists the
other 24:

- `__hash__` with the type of the hasher in brackets, on a type or as a value (`lh13`,
  `li10`, `li29`);
- what else a dictionary has: `deinit_with` (`dg_copy`, #1596), its last parameter by name, `S=`
  (`db_dict_kwS`), and a type of the program that makes hashers (`db_own_builder*`), which wait for #1329;
- questions about the type of a writer or a hasher that the library gives (`writer_type_copyable`,
  `hasher_type_traits`), and the name of the type of a table with a hasher of the program (`dc_name_set`), which wait for #1329;
- the class of an error about a trait with parameters in brackets, as the type of a field or as a
  constructor (`trait_type_6`, `trait_type_13`, #1596);
- views in tables and lists, with any hasher: an `Optional` of a view as a value of a dictionary, a counter
  of views, `Dict[_, Int]` as a parameter, and a list literal of views that is an argument or in another list
  (`hv_*`, #1329), and pointers as values (`hv_h_ptr`, `hv_p_ptr`, #1822).
