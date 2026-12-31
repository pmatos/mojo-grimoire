# Feature: complex numbers

The probes of #2507, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover `std.complex`: `ComplexSIMD`, its short names `ComplexScalar`,
`ComplexFloat32` and `ComplexFloat64`, and the function `abs` of that package.
A second folder, [complex-forms](../complex-forms/README.md), holds the probes
of the round that tried to break this rule; their names start with `h_`, `j_`, `l_`,
`r_` or `random_TYPE_`. The rule of both folders is here.
The parts are numbers and vectors, whose rules are settled in
[floats](../floats/README.md) (#1028), [integers](../integers/README.md)
(#1331), [simd](../simd/README.md) and
[vector-lengths](../vector-lengths/README.md) (#1813).

The exponential of a complex number is not here: its sine and cosine leave the
last digit open ([math](../math/README.md), point 9).

## Rule

This rule explains the recorded result of every probe in the two folders. The
hypothesis was "a struct of two vectors, whose operators are the formulas of a
school book, with each step rounded". The struct held, down to its traits, its
overloads and the class of each rejection. The formulas did not: where a
product is added to something, one product is fused with the sum, so it is not
rounded first, and which one it is decides the last digit. The second round changed
what tells the type of a number, what `{…}` and `[…]` do beside `*`, and what works at
compile time. Below, `V` is the
type of a part, `SIMD[DType.t, n]`, and `T` that of one lane.

1. **The type.** `ComplexSIMD[DType.t, n]` is a struct with two fields `re` and
   `im` of the type `V`. `ComplexScalar[DType.t]` is the one with one lane, and
   `ComplexFloat32` and `ComplexFloat64` are two of these. They are the same
   types, not conversions (`t_scalar`, `t_one_lane`).
   - The brackets take `dtype` and `length`, by position or by name (`t_kw`,
     `t_short`, `t_scalar_kw`); `ComplexScalar` leaves only `dtype`, and
     `ComplexFloat64` nothing (`t_kw_size`, `t_scalar_two`, `t_f64_args`,
     `t_scalar_of_name`, `t_type_int`, `t_too_many`, `t_len_var`).
   - `t` is any type of number, or `bool` (`t_ints`, `t_dtype_bool`). A number of bools
     can be made, compared and printed, and every arithmetic on it is
     `violatedConstraint` where it is instantiated (`h_bool_*`, `o_bool_dtype_add`,
     `m_bool_norm`, `h_z_unused_bool`). `n` is a power of two, which is checked where a
     function that uses the type is instantiated, after its type errors (`t_len3`,
     `t_len0`, `z_unused_len`, `z_field_len`, `z_len_then_type`).
   - In an annotation, `ComplexSIMD`, `ComplexScalar` and
     `ComplexSIMD[DType.t, _]` take the rest from the value, and
     `ComplexSIMD[DType.t]` is `arityMismatch` (`t_ann_*`).
   - Its members are `dtype` and `type`, which are the same, `length`, a
     `SIMDLength`, and `element_type`, which is `V` (`t_members`,
     `t_member_of_value`, `t_element_call`, `t_element_new`).
2. **Making one.** There are three initializers, and a call that fits none is
   `noMatchingInit`.
   - `C(re, im)`, where `im` is 0 when left out and `re` is never (`c_one`, `c_two`,
     `c_kw`, `c_none`, `c_kw_im_only`). Each part converts to `V` as an argument does: a
     literal, or a `T`, which fills every lane, or a list literal of `n` values, but no
     `Int` and no other type (`c_int_var`, `c_f64_to_f32`, `c_bool`, `l_splat`,
     `l_vec_scalar_im`, `l_list_parts*`, `l_wrong_*`, `h_list_one`). A constant with no
     type of its own is a literal (`h_comptime_int`), and one too large for the type
     wraps (`h_int8_big`).
   - `C(from_interleaved=v)` and `C(from_deinterleaved=v)`, by keyword alone, where
     `v` has `2 * n` lanes. The first takes a real and an imaginary part in turn,
     the second all real parts and then all imaginary ones (`l_inter*`,
     `l_deinter*`, `g_interleaved`).
   - Two misfits are found late, where the call is instantiated, after every type error:
     a list with the wrong number of values, still `noMatchingInit` (`l_list_parts_bad`,
     `h_list_wrong`, `l_list_wrong_*`), and a fraction for integer parts,
     `violatedConstraint` (`h_int_frac`, `h_int_mul_frac`, `t_infer_lit_mix`).
   - Nothing converts to a complex number implicitly, not even a number (`c_implicit_*`,
     `n_param_lit`, `n_return_lit`, `n_list_lit`, `n_ternary_lit`). Where one is
     expected, `{re, im}` is a call of an initializer (`c_brace*`, `h_brace_*`,
     `n_param_brace`, `n_return_brace`, `n_list_brace`, `m_fma_brace`,
     `h_default_brace`). A list or a tuple is not (`c_list_lit`, `c_tuple_lit`). A `{…}`
     or `[…]` that does not fit is `noMatchingInit` for a variable, a result or an
     element (`c_list_lit`, `j_ret_brace_misfit`, `j_elem_brace_misfit`), and
     `typeMismatch` for an argument or an operand (`j_arg_*`, `h_brace_add_three`,
     `h_list_add`, `j_eq_misfit`).
   - **What the brackets leave out** is told by the first argument, `re` even when `im`
     is written first (`h_infer_im_lit_kw`), and `im` then converts. This holds for the
     call, for `{…}` under an open annotation, and for `{…}` given to a function with
     parameters (`t_infer_*`, `h_infer_*`, `t_no_brackets_brace`, `h_brace_open_vec`,
     `j_brace_half`, `j_g_brace`, `l_g_brace_*`, `l_open_brace`). It depends on whether
     the number of lanes is known.
     - Known, as in `ComplexSIMD[length=2]` or `ComplexScalar`: whatever converts to a
       vector of some type tells `t`. That is a vector of `n` lanes, one value or a
       literal, which fills the lanes, a list literal, by its first value, and also
       `from_interleaved` and `from_deinterleaved` (`h_infer_len_*`, `j_len_*`,
       `h_infer_inter_scalar`, `h_infer_inter_len`, `j_inter_scalar_*`, `l_len_list_*`,
       `r_len_list_first`, `l_scalar_*`). A `Bool` fits one lane, and is
       `violatedConstraint` for more (`l_scalar_bool`, `j_len_bool`, `l_bool_vec`).
     - Not known, as in `ComplexSIMD` or `ComplexSIMD[DType.t]`: only the type of the
       argument tells `n`. A literal is an `Int` or a `Float64`, and tells one lane. So
       `ComplexSIMD[DType.float64](1.5, 2)` is right and
       `ComplexSIMD[DType.float32](1.5)` is `noMatchingInit`, as the literal is no
       `Float32` (`t_dtype_only*`, `j_dtype_*`, `h_infer_dtype_var`). A `Bool`, a list
       literal, `from_interleaved` and `from_deinterleaved` tell no `n` (`t_infer_bool`,
       `h_infer_list`, `l_dtype_list`, `l_inter_infer`, `h_infer_inter_dtype`).
3. **The parts** are ordinary fields: they are read, written, referred to and
   passed `mut`, whole or by the lane (`l_field_*`, `l_lane_set`, `l_ref_field`,
   `n_mut`, `m_swap_parts`). The number itself has no subscript, length or loop,
   and does not unpack (`l_index`, `l_len`, `l_iter`, `n_unpack_self`).
4. **The operators**, on `x = a + bi` and `y = c + di`. `fma(p, q, r)` is
   `p * q + r` rounded once, and every other operation is rounded by itself.

   | Expression | Real part | Imaginary part |
   | --- | --- | --- |
   | `x + y`, `x - y` | `a + c`, `a - c` | `b + d`, `b - d` |
   | `-x`, `x.conj()` | `-a`, `a` | `-b`, `-b` |
   | `x * y` | `fma(a, c, -(b * d))` | `fma(a, d, b * c)` |
   | `x * s`, `s * x` | `a * s` | `b * s` |
   | `x / y` | `fma(a, c, b * d) / m` | `fma(b, c, -(a * d)) / m` |
   | `x.fma(y, z)` | `fma(a, c, -fma(b, d, -z.re))` | `fma(a, d, fma(b, c, z.im))` |
   | `x.squared_add(z)` | `fma(a, a, fma(b, -b, z.re))` | `fma(a, b + b, z.im)` |

   Here `m` is `y.squared_norm()`. `x.squared_norm()` is `fma(a, a, b * b)`, and
   `x.norm()` and `abs(x)` are its square root, rounded once.
   - So `x.fma(y, z)` is not `x * y + z`, and `x.squared_add(z)` is not
     `x.fma(x, z)`, in the last digit (`d_fma_*`, `d_sqadd_*`). `x * y` is
     `y * x` but for the last digit of the imaginary part (`d_mul_*`).
   - It holds for each of the four ordinary types of floats, for numbers and
     lanes, constants and values known at run time (`d_*`, `d_lanes_same`,
     `d_const_same`), with every sign of a zero (`d_sign_*`) and for infinities and NaN
     (`d_special_mul`).
   - The size is computed as written, with no scaling: `abs` of a number whose square
     overflows is `inf`, and a quotient by one is 0 or NaN (`m_overflow`, `m_underflow`,
     `m_huge*`, `m_subnormal`). Both parts of a quotient by zero are NaN (`m_div_zero`,
     `j_div_zero`); by a number that is not zero but whose square is, they can be
     infinite (`m_huge*`, `l_div_inf_zero`). `norm` of an infinite and a NaN part is NaN
     (`h_norm_special`, `h_method_special`, `h_scale_special`).
   - On integers the formulas wrap, and `/` truncates (`o_ints`, `o_int8*`, `o_uint8`,
     `o_div_ints`, `o_vec_ints`, `m_int_conj`, `m_div_int_zero`). `norm` and `abs` of
     them are rejected where they are instantiated (`m_int_norm*`, `m_int_abs`,
     `g_int_norm_*`, `z_int_then_type`), and not in a branch of `comptime if` that is
     not taken (`h_g_norm_guard`). A quotient whose `m` is 0, by zero or as the squares
     wrap to 0, is a zero divisor of an integer `/` and is left out for the same reason
     ([integers](../integers/README.md), point 3): `-O0` aborts.
5. **What an operator takes.** Both sides are complex numbers of the same type,
   but `*` also takes one `T` on either side, also for several lanes.
   - Neither side converts, but `s` may be a literal (`o_scalar_*`,
     `o_dtype_int`). `+`, `-`, `/`, `==` and `!=` with anything else on the right are
     `typeMismatch`, and `*`, which has two forms, `noMatchingMethod` (`o_add_*`,
     `o_sub_*`, `o_div_*`, `o_mix_*`, `o_int_var_right`, `o_f32_right`, `o_simd_right`,
     `o_eq_lit`, `o_eq_mix`). With a number on the left the error is that of the number:
     `typeMismatch` for a value and `noMatchingMethod` for a literal
     (`o_*_scalar_left`, `o_*_lit_left`, `o_int_var_left`, `o_simd_left`).
   - `c + {1, 2}` is fine, and so are `-`, `/`, `==` and `!=` (`o_brace_right`,
     `h_brace_ops`). `*` and `*=` take `{…}` as a complex number or as a `T`, whichever
     its values can make. If both, the call is `ambiguousCall`: `{2}`, `{x}`, `{1, 2}`
     (`o_brace_mul`, `h_brace_mul_one`, `h_brace_imul`, `j_mul_float_var`,
     `j_vec_mul_brace*`). `{re = 1, im = 2}` and `{from_interleaved = v}` make only the
     first (`h_brace_mul_kw`, `j_mul_inter`, `j_imul_brace`), and `{}`, `{i}` with an
     `Int` and `{1, 2, 3}` only the second, by the rule of [vectors](../simd/README.md),
     so that `c * {1, 2, 3}` is `c * 1` (`j_mul_empty`, `j_mul_int_var`,
     `h_brace_mul_three`).
   - `[2.0]` is a `T` beside `*`, and a list of two is `noMatchingInit`, found late
     (`h_list_mul`, `j_mul_list_two`, `j_vec_mul_list`, `l_list_mul_then_type`).
   - On the left of `*`, `{…}` and `[…]` are the `T` of `__rmul__`, which has one form:
     `{2, 3} * c` is `2 * c` (`j_list_mul_left`, `l_list_left_*`, `l_brace_left_mul`,
     `r_brace_left_*`). On the left of `+` they are `missingMethod` (`h_brace_left`,
     `l_list_left_add`, `r_brace_left_add`).
   - A type of the program can stand on the right, with `__radd__` and the like
     (`n_own_mul`, `h_own_radd`).
   - `*=` is the only augmented operator. The other operators, `+=` included, are
     `missingMethod`, and so is a truth value (`o_aug_*`, `o_no_*`).
   - `x == y` is one `Bool`: every lane of both parts is equal, by the rule of floats,
     so a NaN is equal to nothing and the sign of a zero does not count
     (`o_eq`, `o_eq_vec`, `o_eq_special`).
   - The methods behind them can be called by name. Their parameters are `rhs`, `lhs`
     for `__rmul__`; that of `__ne__` takes no keyword (`h_eq_kw`); those of `fma` are
     `b` and `c`, and that of `squared_add` is `c` (`o_dunder*`, `m_fma_*`,
     `m_sqadd_*`).
6. **`abs`** of the package hides that of the prelude in a file that imports it, so
   `abs(-3)` is `typeMismatch` there (`m_abs_*`, `i_star_abs`, `i_abs_only`). Without
   the import, `abs(c)` is `typeMismatch` (`i_abs_prelude`). It has one parameter, `x`.
   `std.math` passes on the `abs` of the prelude, so by the rule of
   [names](../names/README.md) the later of two star imports, of `std.complex` and of
   `std.math`, decides, a named import comes before both, and the named imports of both
   are an error (`h_i_math_star*`, `j_i_*`).
7. **Printing.** One lane is its real part, and then, if the imaginary part is not 0,
   ` + `, that part and `i`. So `3 - 4i` prints as `3.0 + -4.0i`, a zero of either sign
   is left out, and a NaN is not (`p_plain`, `p_no_im`, `p_nan`, `p_inf`). Each part
   prints as its type does (`p_digits`, `p_ints`). Several lanes stand in brackets,
   with `, ` between them (`p_vec`, `p_vec4`, `l_lanes1`).
   - `repr` is `ComplexSIMD[float64, 1](3.0 + 4.0i)`, with the name of the `DType`
     alone and the number of lanes (`p_repr`, `p_repr_vec`).
   - `String`, `format`, t-strings and the containers use these two (`p_*`).
   - A writer gets the pieces of each number, by the rule of
     [writers](../writers/README.md), and every other part of the text as one piece:
     `[`, `, `, ` + `, `i`, `]`, and of a `repr` the name, `[`, the `DType`, `, `, the
     pieces of the length, `]`, `(` and `)` (`p_own_writer`).
8. **Traits.** It is `Writable`, `Equatable`, `TrivialRegisterPassable` and what that
   brings, `ImplicitlyCopyable`, `Movable` and `Deinitable`. It is not `Hashable`,
   `Comparable`, `Absable`, `Boolable` or `Defaultable`, nor anything else that a number
   is, and the functions of `std.math` do not take it (`q_*`, `h_sqrt`). So it is no key
   and no element of a set, and does not sort without a function that compares
   (`q_list_sort`, `q_list_sort_by`), while `in`, `count` and `==` of a list work
   (`q_list_of*`). A variable still holds its value after `c^` (`n_xfer_*`).
9. **Names.** They must be imported from `std.complex` or `std.complex.complex`, by any
   form of an import (`i_*`). `std.complex` has these five names alone (`i_missing*`). The
   name of the type in a message, and by reflection, is that of `ComplexSIMD` (`k_name`).
10. **In other constructs** it is any small struct: a parameter, a default, a result, a
   field, an element, a variadic argument, held by a closure, behind a pointer, in a
   loop, in `try` and in a struct whose destructor prints (`n_*`). Operands are
   evaluated from left to right, and a variable among them is read after the calls
   beside it, by the rule of [operand-order](../operand-order/README.md) (`e_*`).
   - In a function with parameters, `ComplexSIMD[D, W]` tells `D` and `W: SIMDLength`,
     but not `W: Int`, as a vector does (`g_both`, `g_len`). A parameter `a: ComplexSIMD`
     is open, and `a.dtype` and `a.length` name the rest (`g_open*`). The body is
     checked once for all types (`g_unused_bad`, `z_generic_bad`).
   - It works at compile time, with the same digits (`k_*`, `h_k_*`, `d_const_same`,
     `random_const_*`), and so do overflow and a quotient by zero (`l_k_*`). `norm` and
     `abs` differ: where the sum of the squares is infinite or NaN they are
     `failedEvaluation` (`l_k_over_norm`, `r_k_norm_nan`), but not in a function that
     nothing calls (`r_k_norm_never`), for integers too (`h_k_int_norm`), and so is an
     integer quotient by zero (`l_k_div_int_zero`). Of several lanes `norm` works only
     when the lanes of the result differ (`r_k_norm_vec`, `r_k_norm_same*`), a likely
     compiler bug, see below. These are the limits of a square root at compile time,
     which `sqrt` of `std.math` has too ([math](../math/README.md)).
   - As a parameter, two values are the same when they are written so, or are the same
     parts: `P[C(1)]` is `P[C(1, 0)]`, but `P[C(1, 1) + C(0, 1)]` is not `P[C(1, 2)]`
     (`h_k_param_same`, `j_k_param_*`).
   - `match` takes it with `==` or by its parts (`h_match_*`).
   - Of two errors the first in the order of the text is reported, in the phases that
     every type has (`z_*`, `h_z_*`). An augmented operator on a number that cannot
     change is `immutablePlace` before its right side is looked at (`h_z_imm_*`); on one
     that can, an unknown name on the right comes before a missing operator
     (`h_z_aug_order`).

## Rejections without a class

These messages match no pattern of `tests/conformance/diagnostics.json`, so their
probes record no class.

| Message | Probes |
| --- | --- |
| `SIMD vector length must be a power of two`, as for a vector ([simd](../simd/README.md)) | `t_len3`, `t_len0`, `j_k_len3` |
| `call intrinsic signature i32 (i32) to overloaded intrinsic "llvm.sqrt"`, for `norm` of integers | `m_int_norm*`, `m_int_abs`, `g_int_norm_generic` |
| `failed to produce an archive for the module`, for an 8-bit float part that is compared with 0 | `t_f8_print` |
| `package 'complex' does not contain 'Complex'` | `i_missing*`, `h_i_missing_then_type` |
| `package 'complex' has no declaration 'Complex'`, after `import` | `h_i_module_missing` |
| `import of 'abs' is ambiguous` | `j_i_math_abs_*` |
| `LLVM Translation failed for operation: builtin.unrealized_conversion_cast` | `r_k_norm_same` |
| `unable to locate module 'complex'` | `i_short` |

The last is a likely compiler bug: at compile time, an intrinsic of LLVM whose result
has equal lanes gives one number in place of the vector
([issue-2507-constant-lanes.json](../../../docs/conformance/compiler-bugs/issue-2507-constant-lanes.json)).
So is, less surely, the failure of a square root of an infinity or a NaN at compile time
([issue-2507-constant-sqrt.json](../../../docs/conformance/compiler-bugs/issue-2507-constant-sqrt.json)).
The second is a likely compiler bug, a poor message, with a draft report in
[issue-2507-int-norm.json](../../../docs/conformance/compiler-bugs/issue-2507-int-norm.json).
Others reported the overflow of `abs` and `/`, which point 4 describes, and Modular
accepted both reports
([issue-2507-overflow.json](../../../docs/conformance/compiler-bugs/issue-2507-overflow.json)).
The proposed fixes change the last digit of many results.

## Predictions

- A script computed every operation of point 4 in exact arithmetic, for each way to
  order and fuse its steps: three for a sum of two products, 11 for `fma` and 18 for a
  quotient. On 160 random numbers each of `float64`, `float32`, `float16` and
  `bfloat16`, one by one and in vectors of 4 lanes, only the formulas of the table gave
  every digit, and `-O0` and `-O3` agreed. The `d_*` probes hold numbers that tell the
  formulas apart.
- The signs of zeros in `d_sign_*` and `d_special_mul`, 4,652 characters, are as
  the table predicts with the `fma` of Python.
- `random_*` are 12 random programs, each with 12 expressions, whose 144 results were
  predicted from the table.
- `random_TYPE_N` and `random_const_TYPE_N` in complex-forms are 25 more: ten types of
  integers and the four of floats, 1, 2 and 4 lanes, products with numbers on both
  sides, `*=` and `norm`, at run time and at compile time. All 270 lines are as
  predicted.
- For the other probes of complex-forms the result was written down before the run. Of
  281, 24 were wrong and 29 not known; the rule now explains them. A last round of 13 was
  right in every line. 52 that repeated a probe were left out.

## Probes

Each `NAME.cases.json` holds one subject: `construct`, `lanes`, `operators`, `methods`,
`printing`, `traits`, `names`, `context` (other constructs, and functions with
parameters), `order` (of evaluation), `errors` (which one comes first), `rounding`, and
`random`. `later` holds what later rounds asked about any of them. The model agrees with
all but `t_f8_print` (8-bit floats, #2501).
