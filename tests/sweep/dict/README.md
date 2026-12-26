# Feature: dictionaries

A feature of the rule loop (#1770)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder covers `Dict`: its literal, its subscript, its methods, its
loops, and when it copies and destroys its keys and values. It holds the
rule on braces and on the hash table for sets too.
[BRACES.md](BRACES.md) has the rules on `ref` keys, `fromkeys`, `keep_if` and braces.
[set](../set/README.md) has what sets add, and
[in-operator](../in-operator/README.md) the operators `in` and `not in`.
The feature combines with settled rules: the order of operands
([operand-order](../operand-order/README.md), #1582), copies and moves
([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592) and the type of a literal
([literal-types](../literal-types/README.md), #1598).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis said that a dictionary is
a list of pairs that looks its keys up. The probes kept that for its value,
its printing and its loops. Copies and deaths follow the slots of a hash
table instead (point 8), and a dictionary literal copies each pair twice.

1. **Braces.** `{k: v, …}` is a dictionary and `{a, b}` a set, with a
   comma allowed after the last one (`l_trailing_comma`, `sy_multiline`).
   `Dict` is in the prelude.
   - `{}`, or braces around one value or several, where a type `T` is
     expected build a `T` as `T(…)` does, whatever `T` is
     (`l_empty_typed`, `mg_struct_brace`, `mg_struct_brace_kw`,
     `mg_int_brace`; `mg_dict_typed_set` has no such initializer). `{}`
     where nothing is expected is `invalidType` (`l_empty_lit`), and
     `noMatchingInit` in `{1: {}}` and `len({})` (`mg_dict_empty`,
     `mg_len_empty`).
   - Where a dictionary type is expected, each key and each value
     converts to its type, by the types of a `var`, an assignment, an
     argument, a `return`, an element of another literal and the right
     side of `==` and `|` (`l_typed_conv`, `l_arg_ctx`, `l_ret_ctx`,
     `mg_assign_ctx`, `mg_elem_ctx`, `mg_eq_ctx`, `mg_or_ctx`). What does
     not fit is `noMatchingInit` (`mg_typed_keywrong`), except a float
     literal for an integer, `violatedConstraint` (`mg_typed_float_int`).
   - Where nothing is expected, the **first pair** alone gives the types
     of the keys and of the values, each as `var x = …` would. The later
     pairs convert to them: `{1: 2.5, 2: 1}` is accepted (`mg_f_i`) and
     `{1: 1, 2: 2.5}` is not (`mg_i_f`, `mg_i_str`). A list or set
     literal merges the types of all its elements instead.
   - A tuple keeps the type it has by itself: `(1, 2)` is no
     `Tuple[Float64, Int]` (`tk_conv_t_annot`, `tk_conv_t_in`), and a set of
     `(1.0, 2)` and `(1, 2)` is `typeMismatch` (`tk_conv_t_setelems`).
   - `Dict({…})` takes its parameters from the literal (`l_ctor_bare`),
     and `Dict[K, V](capacity=n)` is empty (`so_capacity`). No initializer of
     `Set` or `Counter` has a name for an argument, so `Set[Int](capacity=4)` is
     `noMatchingInit` once its arguments are typed (`names1_*`). There is no
     initializer from a list of pairs (`so_ctor_items`).
   - A key given twice keeps its first place and its last value
     (`l_dict_dup`).
2. **Evaluating the literal.** All keys are evaluated first, left to
   right, then all values (`ord_lit_mix`, `ord_lit_T`), by the
   operand-order rule, so a place is read after the calls that follow it
   (`oo_lit_changes`). They are held in hidden temporaries.
   - Then, for each pair, the key and the value are copied, those copies
     are copied again into the table, and the first copies die, key first
     (`l_dict_lit_T`). An equal key already there dies, then its value
     (`k_lit_dup`). At the end the temporaries die: all values first to
     last, then all keys first to last.
   - So both types must be copyable, `noMatchingInit` otherwise
     (`l_dict_lit_M`, `l_dict_lit_KM`).
   - An error in the literal destroys what was evaluated before it
     (`raise_lit_key`, `oo_lit_raise_missing`).
3. **Keys.** The key type must be `Hashable`, `Equatable` and `Movable`.
   Anything else is `typeMismatch` wherever the type is written
   (`kt_nohash`, `kt_noteq`, `kt_param3`, `kt_field`, `kt_nested`), and
   `noMatchingInit` in a literal (`l_dict_nohash`). Numbers, `Bool`,
   `String`, tuples, lists, arrays, `Optional`, sets and dictionaries are
   keys when what they hold is; `None` is not (`kt_none`). A set also needs
   elements that can be copied (`tk_setofm`). `KeyElement` is the three
   traits together: a type that meets them meets it unnamed (`tk_ke_struct`),
   and it gives no `copy` (`tk_ke_no_copy`).
   - Two keys are the same when their hashes are equal and the stored
     key's `__eq__`, called with the other, returns `True` (`h_collide`,
     `t_tags`). `__eq__` is never called for two different hashes
     (`t_hashdiff`). `-0.0` is `0.0`, and a NaN is a new key each time
     (`kt_key_bools`, `kt_key_nan`).
   - An operation hashes the key it is given once. Hashes are stored:
     growth, `copy`, `update`, `|` and `==` call no `__hash__`
     (`h_ops`, `h_grow`, `h_lit`).
4. **`d[k]` reads a place late.** The key is evaluated with the other
   operands, and the lookup is a late getter of the operand-order rule:
   `print(d[2] + e(5))` calls `e` before it finds that 2 is missing
   (`ord_get_missing_vs_later`, `oo_two_gets`, `ord_get_changes`).
   - It gives a reference to the value: a copy, a move or a `mut`
     argument follow the rules for the element of a list (`o_get_mut`,
     `o_get_ref`, `ow_unused_get`; `d[k]^` is `transferFromElement`,
     `x_move_out`). A key made for the lookup dies right after it, before
     the value is used (`o_get_keyowner`).
   - A key that is not there raises `DictKeyError[K]`, printed as
     `DictKeyError[String]()` (`h_errname_types`). `K` has the name that it has
     inside another type's: a number is `SIMD[DType.float64, 1]`, a tuple
     `Tuple[<unprintable>, {}]` (`tk_miss`), and so in `EmptyOptionalError[K]` (`en_*`). A statement `d[k]`
     alone looks nothing up (`oo_stmt_missing`); `_ = d[k]` and a
     variable that nothing reads do (`oo_discard_missing`,
     `oo_unused_missing`).
   - The key of `d[k]`, read or stored, and of `pop(k)` is a `ref`
     parameter: a literal converts to its type, but a variable or the result
     of a call does not. With `Optional[Int]` keys `d[1]` is fine and `d[i]` is
     `typeMismatch` (`tk_conv_o_get`, `tk_conv_o_getcall`), and `pop(i)`
     `noMatchingMethod` (`tk_conv_o_m_pop`). The other methods and `in` convert.
     `d[1, 2]` is never a tuple key.
   - A literal key that converts is copied into the table, so
     `d[[1]] = 2` is `implicitCopy` (`tk_own_list`, `tk_list`, `tk_set_key`).
5. **`d[k] = v` stores a pair.** Key and value are evaluated left to right
   and go to the table as copies or moves by the transfers rule
   (`o_set_order`, `o_set_var_last`, `o_set_var_later`). A key held in a
   variable is read when the store runs (`ord_setitem_var_key_changes`).
   - Where the key exists, the pair keeps its position but **the new key
     replaces the old one**: the old key dies, then the old value
     (`o_set_over`, `k_over`).
   - `d[k] += v`, `d[k].n = v`, `d[k][i] = v` and a `mut` argument go
     through the reference of point 4: they keep the stored key and raise
     when it is missing, after the right side has run
     (`oo_aug_keyplace`, `ord_missing_aug`, `o_field_missing`).
   - Errors come in this order: a key that does not fit and a value that
     does not fit, both `typeMismatch`, then a dictionary that cannot
     change, `immutablePlace` (`er_get_key_vs_val`, `er_ro_vs_key`,
     `er_ro_vs_val`, `x_readonly`). `pop` on one that cannot change is
     `noMatchingMethod` (`x_readonly_pop`).
6. **Methods.** The arguments of a call die when it ends, unless the call
   keeps them.
   - `get(k)` copies the value into an `Optional`, and `get(k, x)` gives
     a copy or `x`; a hit destroys `x` before it copies (`o_get_opt`,
     `o_get_default`). `find` is `get`.
   - `pop(k)` moves the value out and destroys the stored key, then `k`;
     it raises as `d[k]` does (`o_pop_T`, `o_pop_miss`). `pop(k, x)` does
     not raise, and a hit destroys `x` first (`o_pop_T_def_hit`).
   - `popitem()` takes the pair stored last (`k_popitem_order`) and
     raises `EmptyDictError` on an empty dictionary (`o_popitem_empty`).
     `.reap_key()` and `.reap_value()` take a part out of the pair
     (`ow_entry_reap`), and `p.value^` is `partiallyDestroyed`
     (`ow_entry_xfer`).
   - `setdefault(k, x)` gives a reference to the value; when `k` exists
     the stored pair stays, and `x` then `k` die (`k_setdefault_dup`).
   - `insert(k, v)` stores as point 5 does, and gives the old pair in an
     `Optional`, its old key included (`k_insert_dup`).
   - `update(f)` and `d |= f` store a copy of each pair of `f`
     (`k_update`, `k_ior`), and `d | f` is a copy of `d` updated with `f`
     (`k_or`). `copy()` copies every pair; there is no implicit copy
     (`o_copy_impl`, `implicitCopy`).
   - `==` compares the lengths, then looks up each pair of the left side,
     in order, and stops at the first difference (`eq_len`, `eq_vals`,
     `eq_missing`). There is no `<` (`o_lt`).
   - `clear()`, `take_items()`, `keep_if(f)`, `Dict.fromkeys(l, x)`,
     `len`, a truth value (`o_bool`) and `hash` work as their names say.
     `print` writes `{a: 1, b: 2}`, strings without quotes (`l_print_*`).
   - A value type that cannot be copied allows storing, moving out,
     `setdefault`, `len`, `in` and `for k in d^`. `get` is then
     `noMatchingMethod`; `find`, `copy`, `update`, `|` and `==` are
     `violatedConstraint`, as is a loop over `d` (`m_*`).
7. **Loops.** A dictionary keeps the order in which its keys were first
   stored; a key popped and stored again goes last (`k_keys_order`).
   - `for k in d` and `d.keys()` bind references to the keys,
     `d.values()` to the values, `d.items()` to pairs with the parts
     `.key` and `.value`. `for var` is an implicit copy
     (`k_for_var`): `implicitCopy` for a type that has none and for every
     pair (`lv_*`). `for ref v in
     d.values()` can change the values (`k_values_ref_mut`), a plain
     `for v` cannot (`k_values_mut`). A pair does not unpack
     (`so_items_unpack`, `typeMismatch`), and none of these has a `len`
     or can be printed (`so_iter_*`). `reversed` takes `d`, `d.values()`
     and `d.items()`, but not `d.keys()` (`loop_index_keys_rev`).
   - In generic code, where nothing says that the values can be copied, a loop may still visit
     `d`, `d.keys()` and `d.items()`, or a deque or a linked list of them: only a run with a type
     that has no copies fails. `d.values()` says at once that it needs them
     (`unprovenConstraint`), and `reversed(d)` is no match, for a deque too (`gl_*`).
   - The loop finds its dictionary once, before the first round. So a
     call or an index in `xs[f()].values()` runs once, and the loop stays
     on that dictionary when `i` changes in `for k in xs[i]`
     (`loop_index_*`, `loop_getter_*`). A value that a call gives lives
     until the loop ends, whole, and cannot change: a `for ref` loop that
     changes an element and `take_items()` are `immutablePlace`
     (`loop_made_*`, `loop_member_*`).
   - `for k in d^` moves the keys out: the value dies, the body runs, the
     key dies. The rest die when the loop is left, before the body of
     an iteration that always leaves (`k_for_owned_ref`,
     `k_for_owned_break`). `take_items()` moves the pairs out and empties
     the dictionary (`k_take_items`).
8. **The table decides the order of deaths and copies.** When a
   dictionary dies, is replaced or is cleared, its pairs die in the order
   of their slots, key then value (`t_whole`, `t_dense`, `o_clear`).
   `copy()`, and `|` with it, copies the pairs in that order and keeps the
   slots (`t_copy_order`, `t_copy_layout`). Nothing else shows the slots.
   - There are 16 slots at first. A pair goes to slot
     `hash mod slots`, or to the next one after it, round the end, that
     was never used; a slot whose pair was removed is not used again.
   - An operation that may add a pair looks first whether 7/8 of the
     slots have been used, removed pairs included. If so, it builds a new
     table: of the same size when at most 7/16 of the slots hold a pair,
     of twice the size otherwise (`t_half`, `t_half16`). Pairs enter it
     in the order of the old slots.
   - `clear()` and `take_items()` keep the size (`t_dense`,
     `t_takeloop_order`). A dictionary literal, and `capacity=n`, start
     with the fewest slots of which their pairs take up at most 7/8, and
     at least 16 (`t_capctor`, `t_capacity`); a set literal starts with 16.
9. **The hash.** With `lo` and `hi` the halves of a 128-bit product,
   `fold(a, b) = lo(a·b) ^ hi(a·b)` on 64-bit numbers, all sums and
   products modulo 2⁶⁴. The state starts as `P0`, takes each part of the
   value in turn, and gives `fold(b, P1)` rotated left by `b mod 64`
   (`t_misc`, `t_fltd`, `t_hash_*`, and `t_strs` of the set folder).
   - An integer, a `Bool` or a float of up to 64 bits, as its bits without
     sign extension: `b = fold(b ^ x, M)`.
   - Two words at once: `b = rotl((b + P1) ^ fold(x ^ P2, y ^ P3), 23)`.
     A 128-bit integer is its low and high word; one of 256 bits its low
     half, then its high half (`t_hash_wide`). The lanes of a vector go in
     pairs ([vector-functions](../vector-functions/README.md)).
   - A string of `n` bytes: `b = (b + n)·M`, then pairs of words: for
     more than 16 bytes the last 16, then each block of 16 from the start;
     for 9 to 16 the first 8 and the last 8; for 4 to 8 the first 4 and
     the last 4; for 2 or 3 the first 2 and the last 1; for 1 that byte
     twice; for none two zeros.
   - A tuple, a list, an array and a struct that derives `Hashable` give
     their parts in order, with no length. An `Optional` gives 1 and its
     value, or 0. A set gives the xor of its elements' hashes as one part.
   - `P0 = 0x243f6a8885a308d3`, `P1 = 0x13198a2e03707344`,
     `P2 = 0xa4093822299f31d0`, `P3 = 0x082efa98ec4e6c89`,
     `M = 6364136223846793005`.
   - Open: the hash of a dictionary itself, needed only where one is a
     key. Two equal ones have equal hashes (`so_hash`, `kt_dict`).
10. **References and errors.**
    - A reference to a value is `invalidatedReference` after a store, a
      `pop`, a `setdefault`, a `clear`, an assignment or a `mut` argument
      of the dictionary, whichever key it names (`x_ref_then_*`). Reads
      and a change through another reference, `d[1].n = 5`, keep it
      (`x_ref_then_get`, `x_ref_then_setelem_field`).
    - Two values of one dictionary are one place to a call: two `mut`
      arguments, or one beside a read, are `argumentExclusivity`
      (`x_excl_*`), as are `d.update(d)` and `d |= d`. A number read
      beside one is a copy, and accepted (`x_excl_get_mut_read`).
    - In `except e`, `e` has the type of the error when only one type can
      be raised, and `Error` otherwise (`wt_er`, `wt_er2`, `wt_er3`).
      What can raise in a function that cannot is `raisingCall`
      (`ra_noraise_*`).

11. **`hash` and `Hashable`.** `hash(x)` reads one value whose type
    conforms to `Hashable` and gives a `UInt64` (`hs_type2`). Another type
    is `typeMismatch` (`hs_none`, `hs_no_trait`, `hs_list_bad`), another
    number of arguments `arityMismatch` (`hs_two`, `hs_zero`).
    - A struct says what is hashed in `__hash__(self, mut hasher: H)`, with
      `H: Hasher` or `Some[Hasher]`, by `x.__hash__(hasher)` for each part
      (`hs_call_twice`, `hs_pass_on`). A string or integer literal has no
      `__hash__` (`hs_lit_hash`, `hs_int_lit_hash`), and `hasher.update`
      takes bytes only (`hs_update_int`).
    - A struct without one gives its fields in order (`hs_derive_*`). A
      field without a hash is an error only when a value is hashed
      (`hs_derive_bad_unused`, `hs_nested_unhashable`). So does one whose
      `__hash__` is declared `raises`: it is never called
      (`hs_raising_hash`).
12. **Imports.** `Hasher` and `Set` are known only where the file imports
    them, `from std.hash import Hasher`, on any line among its
    declarations (`im_last`, `im_no_import`). Names of the prelude may be
    imported too (`im_list`, `im_hash`). A declaration of an imported name
    is `duplicate` (`im_and_struct`, `im_fn_named`); a variable may have it
    (`im_var_named`).
    - `(a, b,)`, `import a as b`, `import *`, `import std.hash` and an
      import in a function work as in Python (`im_paren`, `im_as_used`,
      `im_wild`, `im_mod`, `im_in_main`).

## Tested by prediction

- **Ownership.** A generator wrote random functions of 9 statements over
  dictionaries and sets of structs that print their copies and deaths, and
  applied this rule, that of the set folder and the settled ones to predict
  every printed line. The first runs found point 8. After the last change
  to the rule, all 450 of 450 new functions agree. `r_*` are 15 functions
  written after that.
- **The table.** 126 of 126 new random sequences of up to 100 stores and
  pops agree with point 8 on the order of the deaths at the end. So do 120
  of 120 with every operation that may add a pair, `popitem`, `clear` and
  `copy` among them; `t_mixed_*` are four of their kind.

## Probes

`T` prints when it is made, copied (a copy adds 100 to its number) and
destroyed, and `K` does the same as a key, equal when the last digit is.
`M` and `KM` cannot be copied. `KE` prints its calls of `__eq__` and
`__hash__`, and all keys `KC` have one hash. `W` is a type that nothing
converts to, so the error names the type of a value.

- `l_*`, `mg_*`, `sy_*`: literals and their types; `wt_*`: the types of
  results; `kt_*`, `h_*`, `km_*`: keys, hashes and equality.
- `o_*`, `k_*`, `ow_*`, `so_*`, `eq_*`: operations and methods; `m_*`:
  values that cannot be copied; `loop_*`, `lv_*`: loops.
- `ord_*`, `oo_*`: the order of evaluation; `raise_*`, `ra_*`: raising.
- `x_*`, `ro_*`: references, and dictionaries that cannot change; `er_*`:
  which error comes first; `t_*`: the table and the hash; `r_*`: random
  functions.
- `tk_*`: keys that are tuples, optional values, sets or texts, and keys of
  a type given by a parameter (`tk_ke_*`).
- `en_*`: the name of a type in the errors of a dictionary and an optional value.
- `hs_*`: `hash` and `__hash__`; `im_*`: imports; `nm_*`: `DictEntry` in a
  file that does not import it.

Not recorded, since each is a syntax error with no class by design:
`{1: 2, 3}`, `{1, 2: 3}`, `{**a}`, `{*a}`, `{1:}`, `{:1}`, `{1,,2}`,
`{,}`, braces that are not closed and `del d[1]`; nor is an import of a
name or a module that does not exist. Comprehensions, as in
`{k: 1 for k in xs}`, are a feature of their own.

Two kinds of programs are left out as likely compiler bugs, each with a
draft report for #177:

- A loop whose body changes the collection and reads the loop variable
  again is accepted, and reads freed memory
  ([record](../../../docs/conformance/compiler-bugs/issue-1770-loop-variable.json)).
- `for ref k in d` can change a key, and the dictionary then finds the
  entry under neither key
  ([record](../../../docs/conformance/compiler-bugs/issue-1770-key-reference.json)).

## Status

The model has `Dict` and `Set` with their literals, their methods and their loops, `in`, `hash(x)`,
`Hashable` and the imports of the names that it has. `behind.json` lists
every probe here on which it is behind. Among them are most
of `la_*`, which ask when a literal is built as an argument: after all the
other arguments, so its values die first once the call returns. The model
builds it in its turn. A generated program found it (#2046).
