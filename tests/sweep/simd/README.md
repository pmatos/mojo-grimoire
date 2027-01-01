# Feature: SIMD vectors

The probes of #1813
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover `SIMD[DType.t, n]` with more than one lane: how a vector is
made, its lanes, operators, comparisons, reductions, casts, printing, and
its use in other constructs. What one lane does is what the scalar type
does, by the rules of [integers](../integers/README.md) (#1331) and
[floats](../floats/README.md) (#1028). `T` below is the type of one lane.

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was "each lane is the scalar". It held for every operator
and conversion. The probes added what differs from a scalar: `<` is
rejected, `==` gives one `Bool`, a reduction works in halves, and a lane
is a value behind a subscript, not a place of its own.

1. **The type.** `SIMD[DType.t, n]`, or `SIMD[.t, n]`, or with the
   keywords `dtype=` and `length=` in any order (`c_short`, `c_kw`,
   `x_kw_rev`). The length is a compile-time number (`n_widthconst`,
   `n_widthvar`) and a power of two (`c_len3`, `c_len0`, `y_len6`). That
   is checked where a function that uses such a vector is instantiated: a
   function that is never called and a field of a struct that is never
   made may have the length 3 (`x_len_type_only`, `y_len3_fld`,
   `y_len3_op`). With
   length 1 the type is the scalar type (`c_len1`, `x_ctor_len1`), and
   `SIMD[DType.float32](1.0)` has one lane (`c_inferlen`). Nothing infers
   the length or the element type from several values (`c_infer4`,
   `c_infer_all`). As an annotation, `SIMD` and `SIMD[DType.t, _]` take
   both from the value, and `SIMD[DType.t]` is an error (`n_ann_*`).

2. **Making a vector.** `SIMD[DType.t, n](...)` takes
   - nothing: every lane is zero (`c_zero`);
   - one value, which fills every lane (`c_splat`). A literal converts as
     for `T`; a scalar of any type, or an `Int`, is converted as `T(x)`
     does (`c_ctor_i16`, `x_splat_f64_int`). A `Bool` needs the keyword
     `fill=` (`c_bool_splat`, `c_bool_fill`), but a `Scalar[DType.bool]`
     does not (`x_splat_bs`).
     An argument of a call whose type is a vector, as `x` of `xs.append(x)`
     or `fill` of `Array[SIMD[DType.t, n], 2](fill=x)`, takes a number
     literal so, but no `Int`, `Float64` or `Bool` (`fl_*`);
   - `n` values, each of which must convert to `T` implicitly
     (`c_ctor_i32s`, `c_ctor_ints`, `c_int_bool`);
   - a vector of `n` lanes, each converted (`c_ctor_vecf`). Another length
     is an error (`c_ctor_vecw`, `c_ctor_vecn`).

   A list, a tuple, a string or `None` is an error (`c_list_paren`,
   `x_ctor_*`). Where a vector type is expected, a list literal of exactly
   `n` values makes one (`c_list`, `c_list_few`, `x_list_*`), and `{...}`
   is a call of the constructor (`x_brace`, `x_braces3`).

3. **Implicit conversion.** An integer literal, a float literal if `T` is
   a float, and a scalar of exactly the type `T` become a vector with that
   value in every lane. This holds for a variable, an assignment, an
   argument, a default, a result, a field, an element and an operand
   (`c_ann_*`, `x_assign_*`, `n_fn*`, `n_default`, `n_struct`, `n_list*`).
   An `Int` variable, another element type and another length do not
   convert (`c_ann_int`, `c_ann_scalar_bad`, `k_implconv`,
   `x_assign_vec`), nor does a vector to a scalar or to `Bool`
   (`x_scalar_from_vec`, `q_ann_bool`). Where two types meet, in a list or
   a conditional expression, the vector wins, whichever is first
   (`n_list_merge*`, `n_tern*`). A literal argument fits a vector and a
   scalar overload equally well, so the call is ambiguous
   (`n_overload_lit`).

4. **Lanes.** `v[i]` is a `T`. The index is an `Int`: a fixed-width
   integer, a `UInt`, a `Bool`, a slice or a second index is an error
   (`l_idx_*`, `l_slice`, `x_del_idx2`). `v[i] = x` and `v[i] op= x` set a
   lane, and `x` converts to `T` as in an assignment (`l_set*`,
   `z_aug_lane*`). A lane behaves as a value read and written through a
   getter and a setter:
   - The read comes late, as for an array of `Int`: in `v[i] + f(v)`, `f`
     runs first (`e_getlate`). In `v[i] = f(i)` the index is read after
     the call, and `v[i] += f(i)` reads it once more for the store
     (`e_set_late`, `e_set_order`, `e_set_self`).
   - A lane passed `mut` is copied to a temporary and stored after the
     call, the last argument first, so for `two(v[0], v[0])` the value of
     the first parameter stays (`e_mut2`, `e_mutalias`, `e_mutalias2`,
     `l_lanemut`).
   - `ref r = v[i]` is an error (`l_laneref`), and so is a store into a
     lane of an argument or a temporary (`l_immut`, `e_rawset`).

   A vector is not iterable and does not unpack (`l_iter`, `l_tuple_unp`).
   `len(v)` is an `Int`. `v.length` converts to `Int`, compares and
   counts in `range`, but does not print (`p_length*`, `l_len`), and
   `v.dtype` prints as `int32`. `x in v` looks for a lane (`l_in`).

5. **Operators.** `+ - * / // % ** & | ^ << >>`, unary `-` and `~`, and
   their augmented forms, work lane by lane as on `T` (`o_int`, `o_uint`,
   `o_float`, `o_aug`, `checks_*`): integers wrap, `x // 0` and `x % 0`
   are 0 (`o_divzero`, `u_zero_rt`), and `/` of integers truncates
   (`u_tdiv_rt`). Either operand may be anything that converts by rule 3,
   and one that does not is a type error (`o_scalar_*`, `o_width`,
   `o_dtype`, `z_mul_lhs`, `o_list_operand`). What `T` does not have is a
   constraint error: arithmetic on bools, bit operations and shifts on
   floats (`o_add_bool`, `o_neg_bool`, `o_and_f`, `o_shift_f`, `o_inv_f`).
   - The base of `**` must be the vector, and the exponent a vector of the
     same type, an `Int`, or a float literal for a float vector; other
     mixes are a constraint error (`o_pow_*`, `o_litpow`, `z_pow_lhs`).
     A negative exponent of an integer in any lane stops the program
     (`o_pow_vec_neg`, `u_powneg_rt`).
   - A scalar variable cannot take `+=` with a vector (`o_aug_scalar`).

6. **Comparison.** `a == b` is one `Bool`: true when all lanes are equal.
   `a != b` is its negation (`q_eq`, `q_eq_scalar`). `<`, `<=`, `>` and
   `>=` on more than one lane are a constraint error (`q_lt`, `q_lt_lit`,
   `h_ltvarlit`). The methods `eq`, `ne`, `lt`, `le`, `gt` and `ge` give a
   vector of bools, one per lane, by IEEE for floats (`q_meth*`).

7. **Truth.** A vector is true when any lane is not zero; NaN is not zero
   and `-0.0` is (`q_bool_vec`, `y_cond_float`). That goes for `if`,
   `while`, `not` and `Bool(v)`; `a and b` gives one of the two vectors and
   evaluates `b` only if needed (`q_and_vec`, `e_and_calls`). `all(v)` and
   `any(v)` ask about every lane and any lane (`q_all`).

8. **Reductions.** `v.reduce_add()` combines lane `i` with lane
   `i + n/2`, which halves the vector, and repeats until one lane is left.
   The result is a `T`. The order shows with floats: `reduce_add` of
   `[1e8, 1, -1e8, 1]` as `float32` is 2.0 (`r_forder`, `r_forder8`,
   `checks_whole_2`). `reduce_mul`, `reduce_max` and `reduce_min` do the
   same, and `reduce_add[k]()` stops at `k` lanes (`r_size`). `reduce_and`
   and `reduce_or` need integers or bools (`r_and_float`), and
   `reduce_bit_count` is an `Int`. Of a number and a NaN, max and min take
   the number (`r_nan`, `r_nan2`, `u_rednan_rt`).

9. **Conversion and choice.** `v.cast[DType.u]()` and `SIMD[DType.u, n](v)`
   convert each lane as the scalar conversion does; no other type has `cast`, nor has a literal or a `Bool` (`co_*`, `k_cast*`,
   `k_ctorconv`). A scalar type called on a vector is a constraint error
   (`k_int_vec`, `k_float_vec`, `cv_*`), except `Bool(v)` and `String(v)`.
   `m.select(a, b)` takes lane `i` of `a` where `m[i]` is true, else of
   `b`; both arguments are evaluated, and rule 3 converts them
   (`s_select*`).

10. **Moving lanes.** With `v` of `n` lanes:
    - `v.slice[k, offset=i]()` is `k` lanes from `i`, and
      `v.insert[offset=i](w)` puts `w` there. Both must fit, and the
      offset of `insert` is a multiple of the length of `w` (`s_slice*`,
      `s_insert*`).
    - `a.join(b)` is `2n` lanes, `v.split()` a tuple of two halves,
      `a.interleave(b)` alternates, `v.deinterleave()` separates
      (`s_join`, `s_split*`).
    - `v.rotate_left[k]()` with `-n <= k < n`, `rotate_right`, and
      `shift_left`, `shift_right` with `0 <= k <= n`, which fill with
      zero (`s_rot*`, `s_shift5`).
    - `v.shuffle[i, j, ...]()` picks lanes, and `v.shuffle[...](w)` picks
      from `v` then `w`. It needs `n` indices from 0 to `2n - 1`; without
      `w`, those from `n` on pick from `v` again (`s_shuffle*`).
    - `clamp(lo, hi)`, `fma(b, c)`, `is_power_of_two()`, `to_bits()`,
      `abs`, `round`, `divmod`, `min(a, b)`, `max(a, b)` and the functions
      of `std.math` work lane by lane (`s_*`, `f_*`, `u_clampswap`). In
      `min(a, b)` only the second argument converts to the type of the
      first (`z_minlit*`). There is no `sum` of a vector (`f_sum`). More on the
      functions of numbers is in [vector-functions](../vector-functions/README.md).

11. **Printing.** `[1, 2]`, each lane as the scalar prints; `String(v)`,
    `format` and a t-string give the same (`p_kinds`, `p_fmt`,
    `p_tstring`). `repr` gives `SIMD[DType.int32, 2](1, 2)`, and for one
    lane `Int8(1)`, but `SIMD[DType.bool, 1](True)` (`p_string`,
    `p_repr1`).

12. **In other constructs.** A vector is copied implicitly, and the copy is
    independent (`l_copy`); after `a^` the variable still holds its value
    (`n_xfer_use`). It works as a field, an element, a dictionary key and
    in a tuple, an `Optional` or an array (`n_*`, `p_nested`). Storing a
    lane does not initialize a vector (`n_uninit`).

13. **Which error comes first.** Type errors of the whole program come
    before constraint errors, which are found when a function that `main`
    reaches is instantiated (`y_type_then_lt`, `y_lt_then_type`,
    `y_lt_unused_fn`). They do not wait for the code to run
    (`y_lt_never_run`). In one function the first in the text is reported,
    but a wrong length is reported after another constraint
    (`y_list_then_bool`, `y_lt_bool_then_list`, `y_len3_then_lt`). For two
    functions, the one called last can come first (`y_two_fns`).

14. **Bits.** `bitcast` and `pack_bits` come from `std.memory`, not from
    `std.bit` (`bc_no_import`, `pb_import_bit`).
    - `bitcast[DType.t, n](v)` reads the bits of `v`, lane 0 lowest, as `n`
      lanes of `t`; without `n`, as many as `v` has. The number of bits must
      stay the same (`bc_order`, `bc_wrong*`). A number is a vector of one
      lane, and an integer literal an `Int` (`bc_split`, `bc_literal*`). It
      takes and gives no bools (`bc_bool_*`).
    - `pack_bits[DType.t, n](m)` puts lane `i` of a bool vector in bit `i`.
      `n` is 1 when absent, `t` is an unsigned integer type, and there is
      one bit for each lane (`pb_two`, `pb_signed`, `pb_wrong_*`). Without
      brackets it gives the unsigned integer with that many bits
      (`pb_infer*`), which has no `repr` for 2 or 4 lanes.

15. **Vectors of bools.** They have `&`, `|`, `^`, `~`, the reductions but
    `reduce_add` and `reduce_mul`, and `min`, `max`, `clamp`, `abs` and
    `round`; `fma` and `divmod` are constraint errors (`b_*`). A bool lane
    converts implicitly to `Bool`, a lane of another type does not
    (`b_bool_conv_*`, `b_int_fr_lane`). A `Bool` fills no vector implicitly
    (`b_boolvar_impl`, `b_bool_arg`).

16. **A computed number of lanes.** `n` in `SIMD[DType.t, n]` is any
    compile-time `Int`: a constant, a parameter, or an expression of them
    (`w_const`, `w_expr`, `w_z_local`). A `Bool`, a float or a number of
    another type is a type error (`w_z_true`, `w_z_float`, `w_z_uint`).
    - The body of a function with `W` is checked once for all values.
      `SIMD[t, W]` is then neither a vector of 4 lanes nor a scalar
      (`w_s_mix*`), and no constraint fails, not even for `<` (`w_s_lt`) or a
      wrong number of values (`w_unused_lanes`). Each instance checks its own
      constraints (`w_bad3`, `w_s_intbad`, `w_s_listbad`).
    - An argument tells `W` only when it is declared `W: SIMDLength`, not
      `W: Int` (`w_len_infer`, `w_int_infer`), and only when the lanes have the
      right type: a literal is an `Int` here (`w_o_infernum*`, `w_flit`). When
      `W` is open after its argument, a later one is too late (`w_l_int_two`,
      `w_ord`, `w_ord3`). The same holds for a struct's `Self.W`, in a call of its
      initializer or of a static method (`ws_*`).
    - `a.join(b)` and `a.interleave(b)` of two vectors with `W` lanes have `2 * W`
      lanes, also written `W * 2` (`wl_j1` to `wl_j3`). `p.unsafe_load[width=W]()`
      and `p.unsafe_store[width=W](v)` take a `W` known at compile time (`wl_l3`).
    - A `SIMDLength` converts to an `Int`, and `W + 1` is a `SIMDLength` but
      `1 + W` an `Int` (`w_o_radd`, `w_o_addk`). It compares, shifts, indexes
      and counts in `range`, and has no text, no truth and no `abs`
      (`w_o_lt`, `w_o_shift`, `w_o_list`, `w_l_range`, `w_o_str`, `w_o_bool`,
      `w_o_call`). The whole rule, with the lanes of `join` and `split`, is in
      [vector-lengths](../vector-lengths/README.md).
    - `.t` is `DType.t` wherever a `DType` is expected: in brackets, in a
      comparison, and as an argument (`dt_eq`, `dt_bitcast`, `dt_arg`).

## Rejections without a class

These messages match no pattern of
`tests/conformance/diagnostics.json`, so their probes record no class.
The first states a condition of a library function that the program breaks, so
the class `violatedConstraint` fits it, as it does the other messages of this
kind ([the classes](../../../docs/decisions/conformance-classes-comptime.md)).

| Message | Probes |
| --- | --- |
| `SIMD vector length must be a power of two` | `c_len3`, `s_slice_3`, `y_len3_op`, `bc_width3` |
| `failed to run the pass manager`, for `bitcast` of bools | `bc_bool_to`, `bc_bool_from` |
| `invalid call to '__getitem__'`, for a slice | `l_slice` |

## The model

A vector of several lanes is a struct named by its type, with one hidden field
for its lanes, and every operation on it is a hidden call that says the types
it takes and gives (`MojoGrimoire.Core.VectorCall`). The model agrees with
757 of the 775 probes, and with 1,000 more random programs that the rule
predicts. This folder's own `behind.json` lists the others:

- A lane passed to a `ref` parameter (`e_refparam`): the result of any getter
  has the same gap.
- `reduce` with a function of the program (`f_reduce`), and `pack_bits` of a
  mask whose number of lanes is a parameter (`w_s_pack_un`).
- A `Bool` tells no `dt` of a `Scalar[dt]` (`ws_bool_scalar`, `ws_bool_variable`, `ws_bool_init`), and
  `True` is no default value of a `Scalar[DType.bool]` (`wo_bool_default*`).
- A vector as the right operand of an operator that a struct declares (`wo_equal`, `wo_add`, `wo_plain_struct`,
  `wo_several`). A method with a plain name takes it (`wo_named_method`).
- `repr` of an integer type that has no name of its own, which `pack_bits` gives
  for two or four lanes (`pb_infer_2`, `pb_infer_w4`).
- A list of vectors with a length that is no power of two, where no
  vector is made (`x_len_list_only`).
- A float out of range cast to an integer in one lane, where only another lane
  is read (`k_nan_int`).
- `cast` of an integer literal, as in `(3).cast[DType.float32]()`, which has no such
  method (`co_ca8`): the model converts it.

A lane past the end, read or written, is outside the subset, and so is a
constructor with too few or too many values.

## The programs left out

These programs are not recorded. They are kept in the project files under
`simd/left-out/`.

- **A lane past the end**, read or written. The result is garbage or zero,
  and a store with a constant index can destroy the other lanes. Nothing
  checks it, as for the index of an array in D-0009. The model stops there,
  outside its subset.
- **Too few or too many values** in a constructor. Too few leaves lanes
  undefined or crashes; too many are dropped. `modular/modular#7521`
  reports both, and there both are to become errors.
- **An operation that is undefined on `T`** in some lane, whose result
  differs between the optimization levels: the smallest integer `// -1` or
  `% -1`, `/` by an integer zero, a shift by the width or more, a float
  out of range cast to an integer. One such lane can change the others in
  the default build, so the program is outside the subset when it
  evaluates one.
- **`*` on bool vectors**, whose result depends on the level
  ([issue-1331-bool-product.json](../../../docs/conformance/compiler-bugs/issue-1331-bool-product.json)),
  and the sign of a zero that `max` or `min` gives.
- **An operator on constants alone** whose constraint fails, such as
  `Float32(1) << 1`: the compiler skips the constraint and works on the
  bits
  ([issue-1813-constant-operands.json](../../../docs/conformance/compiler-bugs/issue-1813-constant-operands.json)).
  With a variable as an operand the program is rejected, as recorded
  (`g_*`, `h_*`).
- **A vector of `Int128` cast to `float16`**, which crashes the compiler on
  some CPUs
  ([issue-1813-int128-float16-crash.json](../../../docs/conformance/compiler-bugs/issue-1813-int128-float16-crash.json)).
- **A variable of length 3 that is never read**, which only `-O0`
  rejects.
- **A length over 32768**, which the compiler accepts though the
  documentation says that it does not.

## Probes

Each `NAME.cases.json` holds the programs of one subject: `construct`,
`lanes`, `operators`, `compare` (with truth and reductions), `casts` (with
rule 10), `open_lanes` (`join` and memory with `W` lanes, `wl_*`) and `nesting`
(printing and other constructs). `later` holds what
later rounds asked about any of them. `bits` and `bools` were added with the
model, for rules 14 and 15. The templates give the shape: a body of `main`,
one of a `main` that raises or that has the functions of `std.memory`, or a
whole program.

- `r_ok_N` and `r_bad_N`, in `random`: programs from a random generator,
  which predicts the output of the first and the error of the second from
  the rule. Of 644 accepted and 340 rejected random programs, five
  corrected the rule or the predictor (the float `%` and the constructor
  of a scalar from a vector); the last 380 were as predicted.
- `M_T_*` and `R_T_n`, in `checks`: each operator and reduction on random
  vectors against the same on each lane. They print `DIFF` for a
  difference, and only `done` is recorded.

The generator, the checks and the exploratory programs are in the project
files under `simd/`.
