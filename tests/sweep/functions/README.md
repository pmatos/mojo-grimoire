# Feature: everyday functions

A feature of the rule loop (#1824)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder covers the functions of the prelude that are not about text:
`min`, `max`, `abs`, `round`, `divmod`, `pow`, `swap`, `any`, `all`,
`hex`, `bin`, `oct`, `repr` and `index`. [sort](../sort/README.md),
[list-moves](../list-moves/README.md), [math](../math/README.md) and
[asserts](../asserts/README.md) hold the rest of the feature. It combines with settled rules: the order of operands
([operand-order](../operand-order/README.md), #1582), copies and moves
([transfers](../transfers/README.md), #1594), numbers
([integers](../integers/README.md), [floats](../floats/README.md)) and the
type of a literal ([literal-types](../literal-types/README.md), #1598).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis was that each function is
what its name says in Python. Four differ: `round` of an integer, `divmod`
by zero, `min` and `max` with a NaN, and `any` of a single value.

1. **Calls.** Each is an ordinary function: arguments are evaluated by the
   operand-order rule (`mn_order`, `mn_mutarg`, `dm_order`) and a raise in
   one of them ends the call (`mn_raise`). `sorted` and `sum` do not exist
   (`sorted` in [sort](../sort/README.md), `sum`; `unknownVariable`). A
   function with several overloads is no value, `var f = max` is
   `ambiguousCall` (`mn_fnvalue`).
2. **`min` and `max`, the types.** They take one or more arguments, and
   `min()` is `noMatchingInit` (`mn_zero`, `mn_one`, `mn_three`).
   - The type is that of the **first** argument, a literal as `var x = …`
     types it. Later arguments convert to it: a literal
     (`mn_i8lit`, `mn_f_i`, `mn_lit_f_i`; 300 wraps to 44 for an `Int8`,
     `mn_i8_big`) or a type with an `@implicit` initializer (`mn_IM`).
     The other way round is an error: `min(1, a)` with `a` an `Int8`, and
     two numbers of different types, are `noMatchingInit` (`mn_liti8`,
     `mn_i_f`, `mn_i8_int`, `mn_flit_int`, `mn_IM2`). A float literal
     after an integer is `violatedConstraint` (`mn_lit_i_f`, `mn_lit3`).
   - The type that the context expects does not count:
     `var f: Float64 = max(1, 2)` is `typeMismatch` (`mn_ctx_f`,
     `mn_ctx_i8`). `max[Float64](1, 2)` names it (`mn_param`,
     `mn_param2`).
   - The type must be `Copyable` and `Comparable`: numbers, `Bool`,
     `String`, tuples and arrays of those, and structs (`mn_bool3`,
     `mn_string`, `mn_tuple`, `mn_list`). A `List`, which has no order, an
     `Optional`, `None`, a type that only moves and one without
     `Comparable` are `noMatchingInit` (`mn_lists`, `mn_listlt`,
     `mn_opt2`, `mn_none`, `mn_moveonly`, `mn_neq`). String literals give
     a `String` (`mn_strtype`).
   - `min(x=1)` is accepted, `min(x=1, y=2)` is not (`mn_kw1`, `mn_kw`).
3. **`min` and `max`, the value.**
   - Exactly **two** numbers, or two `Bool`s: the smaller or larger one,
     and a NaN loses against a number, wherever it stands (`mn_nan`).
   - Everything else, three numbers included, is a **scan**. The result
     starts as a copy of the first argument. For each later argument `y`,
     `min` asks `y < result` and `max` asks `y > result`; when it is true,
     the old result dies and `y` is copied. At the end the result is copied
     once more, and the scan's own copy dies (`mn_C3`, `mn_Cvars`,
     `mn_Cthree`, `mn_C1`, `mn_MV`). `y > result` calls `__gt__`, which
     calls `result < y` unless the type defines it (`mn_GT`, `mn_C`).
   - So the first of equal values wins (`mn_Cvars`, `mn_Cvars_min`), and a
     NaN stays when it comes first and is skipped otherwise (`mn_nan3`).
   - The arguments are read, not taken: `max(a^, b^)` copies too
     (`mn_Cmove`). Temporaries die after the call.
4. **`abs`** needs the trait `Absable`, which numbers have and a struct can
   have (`ma_absonly`). Anything else, `Bool` and a struct with only the
   method included, is `typeMismatch` (`ab_bool`, `ab_str`,
   `ma_absnotrait`). The least integer
   is its own `abs` (`ab_types`, `ab_min`). The parameter is `value`
   (`ab_kw2`).
5. **`round`** keeps the type of its argument: `round(2.5)` is `2.0`, and
   no `Int` (`rd_type`, `rd_toint`).
   - A float goes to the nearest whole number, and to the even one from
     the middle (`rd_int`, `rd_edge`).
   - `round(x, n)` of a float is `round(x * p) / p`, each step rounded,
     with `p = 10.0 ** n` (`rd_digits`, `rd_f32`). For a negative `n`,
     `p` is the float nearest to `0.1`, `0.01` and so on. Where `p` or
     `x * p` overflows, or `p` is 0, the result is `inf` or NaN (`rd_big`),
     which is reported as `modular/modular#7662`.
   - `round(i, n)` of an integer is `i` for `n >= 0`. For a negative `n` it
     is `i - i % m` with `m = 10 ** -n` in the integer's type, so it rounds
     **down**: `round(1350, -2)` is 1300 and `round(-1250, -2)` is -1300
     (`rd_int_digits`, `rd_int_var`). Where `m` wraps, the
     wrapped value counts, and for 0 the result is `i` (`rd_i8`, `rd_u8`). Reported as `modular/modular#7629`.
   - The parameters are `number` and `ndigits` (`rd_kw`). Another keyword, a
     `Bool` and a `String` are `noMatchingInit` (`rd_kw2`, `rd_bool`,
     `rd_str`).
6. **`divmod(x, y)`** gives a tuple. It takes two numbers of one type
   (`dm_types`, `dm_bool`, `typeMismatch`; `dm_mix`,
   `violatedConstraint`).
   - Integers: `(x // y, x % y)`, and `(0, 0)` for `y == 0` (`dm_int`,
     `dm_uint`, `dm_zero`, `dm_zerovar`).
   - Floats: `r` is `x % y`, and `q` is `trunc(x / y)`, less 1 when `r` is
     not 0 and exactly one of `x` and `y` is negative (`dm_float`,
     `dm_zerof`). That is `(x // y, x % y)` unless `y` is infinite.
   - The parameters are `numerator` and `denominator` (`dm_kw_2`).
7. **`pow(b, e)`** is `b ** e` (`pw_int`, `pw_var`, `pw_neg`, `pw_f_int`).
   `pow(b, e, m)` is `b ** e % m` without overflow (`pw_mod`,
   `pw_mod_inverse_type`), with the sign of `m`. For a negative `e` it is
   the power `-e` of the inverse of `b` modulo `m` (`pw_mod_inverse`,
   `pw_mod_inverse_sign`). Everything is 0 modulo 1 (`pw_mod_zero_exp`).
   The program ends at run time when `m` is 0 or `b` has no inverse.
   Of a literal `b` or `e` it takes the `Int` or the `Float64`: `pow(3, 50)`
   wraps where `3 ** 50` is exact, and does not convert to another type
   (`pw_two_*`).
8. **`swap(a, b)`** takes two places of one type. It moves `a` out, `b`
   into `a`, and what it holds into `b` (`sw_MV`, `zmswapl`); nothing is
   copied, and a type that only moves is fine (`sw_M`).
   - A literal, a value and a place that cannot change are
     `immutablePlace` (`sw_lit`, `sw_noncopy_tmp`, `sw_readonly`,
     `sw_loopvar`), different types `typeMismatch` (`sw_types`), and a
     place without a value `uninitializedUse` (`sw_uninit`).
   - Two places that may overlap are `argumentExclusivity`: one variable
     twice, and two elements of one list, even with different constants
     (`sw_same`, `sw_elems`, `sw_elem_consts`). Two fields of one struct
     do not overlap (`sw_fields`).
   - The same holds of places that a getter, a method or a pointer gives, in `swap`
     and in any function: `swap(b[].x, b[].y)` and `swap(p[].a, p[].b)` work, and so do two
     elements of a tuple. The value and its field, one field twice and two elements of an
     array are `argumentExclusivity` (`sp_getter_*`, `sp_method_fields`, `sp_pointer_fields`).
   - Two instances of one struct that differ in a parameter, an origin too, are different
     types (`sp_other_*`, `sp_pointers_other_origins`). With origins that are
     equal, two elements of one list, `argumentExclusivity` holds (`sp_same_origin`).
   - A reference into a swapped list is no longer valid
     (`invalidatedReference`, `sw_refthen`, `sw_refthen2`).
   - `swap(a^, b)` is accepted (`sw_xfer`).
9. **`any` and `all`** walk whatever a `for` loop can walk by reference,
   with elements that are `Boolable` (`an_list`, `an_set`, `an_dict`,
   `an_range`, `an_nonprint`, `an_llist`, `an_map`). They stop at the
   first element that decides (`an_boolst`). Of nothing, `any` is `False`
   and `all` is `True` (`an_empty`).
   - A single number is accepted too, and is its own truth value (`an_l2`,
     `an_l4`, `an_l5`, `an_intvar`); `True` is not (`an_l1`).
   - A slice, a view and an optional are walked too, and of a dictionary
     its keys, or its values by `d.values()` (`fl_any_views`, `fl_any_dict`,
     `fl_any_optional`, `fl_any_own`).
   - A `String`, its characters, `enumerate(…)`, a tuple, `[]`, no argument
     and two arguments are `noMatchingInit` (`an_strs`, `fl_any_text`,
     `fl_any_points`, `fl_any_pairs`, `an_tuple`, `an_l7`, `an_none`,
     `an_two`, `an_nonbool`).
   - What a loop walks is `iterable`, and a number is `value` (`nf_f17`,
     `nf_f18`, `nf_g2`, `nf_g4`).
   - There are no generator expressions: `any(x > 2 for x in xs)` is a
     syntax error, and `any([x > 2 for x in xs])` is a comprehension
     (`an_comp`).
10. **`hex`, `bin`, `oct`** write the sign, a prefix and the digits of the
    magnitude (`hx`), also for `Bool` (`hx_ty`). `prefix=` replaces `0x`,
    `0b` or `0o` (`hx_pre`). It is given by keyword only, and is a string
    literal or a `StaticString` (`nf_v1`, `nf_prefix_static`), not a `String`
   (`nf_prefix_text`); the number is given by position only (`nf_f20` to `nf_f28`).
11. **`repr`** writes a number as `Int(1)`, `Int8(3)`, `Float64(1.5)`; a
    `Bool` as itself; a string in quotes with escapes (`rp`, `rp2`,
    `rp3`, `rp_str`). A collection writes its type with each parameter
    spelled out, then its elements by `repr` (`rp_list`, `rp_opt`,
    `rp_tup`).
    - A `Writable` struct with a `write_repr_to` writes what that writes
      (`rp_l`, `rp_d`). Any other lists its fields, even with a `write_to` of
      its own (`rp4`, `rp_field_writer`). A type that is not `Writable`, a
      range included, is `noMatchingInit` (`rp_not_writable`, `rp_rng`).
    - Inside the name of another type, an array gives the type of its length
      too (`rp_la`), and a tuple is `Tuple[<unprintable>, {}]` (`rp_lt`).
      Two types deep or more, a name starts with its module, but for `List`,
      `String`, `Bool` and numbers (`rp_t_llo`, `rp_t_lla`, `rp_t_lll`). For a
      struct of the program that is the name of the file, so this is not
      recorded.
    - A dictionary writes `Dict[K, V]({k: v})` and a set
      `Set[T, Hasher=…]({a, b})`, in the order in which they are walked. Inside
      the name of another type both say how they hash, and the module that
      declares this (`rp_dict`, `rp_set`, `rp_dict_dict`, `rp_list3`, in
      [dict](../dict/README.md)).
12. **A type in brackets.** `min`, `max`, `abs`, `divmod`, `swap`, `any`,
    `all`, `len` and `repr` take the one type of their arguments, as
    `abs[Int](3)` (`br_abs`, `br_divmod`, `br_swap`, `br_any`, `fl_typed_len`,
    `rp_br`), also by the name `T` (`fl_named_type`), which is `IterableType`
    for `any` and `all`. Empty brackets leave it open, for every function of
    the prelude (`br_abs_empty`, `fl_empty_brackets`).
    - A function with one declaration, `abs`, `divmod`, `swap` or `chr`, has
      the error of what does not fit: `arityMismatch` for a type too many
      (`fl_two_types`, `fl_two_swap`, `fl_typed_chr`), and that of the argument
      that does not become the type (`br_abs_misfit`).
    - For the others each of these is `noMatchingInit` (`br_round`, `br_pow`,
      `br_hex`, `br_max_two`, `br_max_misfit`, `fl_typed_misfit`,
      `fl_typed_repr`, `fl_typed_any`, `fl_typed_round`).
    - A name that nothing declares is `unknownVariable` for all
      (`fl_unknown_type`).
13. **`index(x)`** is the number that `x` stands for as a subscript, an `Int`.
    - Any integer is converted as `Int(x)` does, without a check of its size
      (`ix_var`, `ix_bracket`, `ix_ct`, `ix_overflow`, `ix_lit_big`). A
      floating-point number and a vector of more lanes are `Indexer`s that give
      none: `violatedConstraint` (`ix_float`, `ix_vec`). `Bool`, a string and a
      struct without the trait are `typeMismatch` (`ix_bool`, `ix_str`,
      `ix_plain_struct`). It takes one argument, by position (`ix_kw`, `ix_none`,
      `ix_two`).
    - A value of `I: Indexer` is one in generic code, for `index(i)` and for a
      subscript of a list, an array or a string, read or written (`ix_gen`,
      `ix_g_*`, `ix_getitem*`). It is no `Int(i)` (`ix_int_conv`).
    - A struct has it by `__mlir_index__` (`ix_user`).
    - `index[Int]` is a value, a function of an `Int`, and `index` alone is
      `arityMismatch`, as for a function of the program (`ix_as_fn`, `ixf_*`;
      [names-values](../names-values/README.md)).

## Predictions

Before a rule was written down, programs were generated at random and
compared with what it predicts:

- 120 of 120 programs of `min`, `max` and `swap` over structs that print
  each copy, comparison and death. 16 are recorded, `g1_*`.
- `round` of floats: 1,200 values for each of ten `n`, all right.
- `divmod` of floats: 3,621 pairs, all right.
- `abs`, `min`, `max`, `round` and `divmod` of `Int`, `Int8` and `UInt8`:
  1,500 pairs each, all right but for the least integer divided by -1.
- `pow` of a negative exponent and a modulus: 150 of 150 right.

## Found by generated programs

The programs are in `generated.cases.json`. The model was behind on `any` and `all`
of a slice or a view (`br_any_view`) and on `pow` of two literals, whose result it took as an
exact literal in a further `%` or `//` (`pw_literal_rest`), until 2026-12-25, and on two more until 2026-12-24: `any` and `all` of a list of numbers
or texts beside an `if False:` (`an_folded_false`), and `swap` of a name that a
pattern binds, `var a, b = …` (`sw_pattern*`).

## What the model lacks

It rejects two fields or tuple elements behind two calls or one pointer
(`sp_getter_fields`, `sp_method_fields`, `sp_pointer_fields`, `sp_getter_tuple`,
`sp_getter_own_two`), and gives `swap` of two values that hold pointers the class
`unknownVariable` (`sp_other_origins`, `sp_same_origin`). They are in `behind.json` and name #2501.

## Not recorded

- `min` and `max` of `0.0` and `-0.0`: which zero comes out depends on the
  optimization level and on whether the values are constants.
- `divmod` of the least integer and -1, for the same reason.
- `pow(6, -1, 9)` and `pow(2, 3, 0)`, which end the program with a message
  on standard output that the runner does not separate from what the program
  prints: "base is not invertible for the given modulus" and "pow() 3rd
  argument cannot be 0".
- Syntax errors, such as `any(x for x in xs)`.
- Errors that have no class yet:

  | Program | The compiler's first error |
  | --- | --- |
  | `hex(1.5)` | `function instantiation failed: constraint failed: Expected integral` |
