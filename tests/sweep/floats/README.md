# Feature: the floating-point types and float literals

The probes of #1028, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover float literals, the eight ordinary floating types and the two
special ones, their arithmetic, conversions, printing and checks. The
integers are [integers](../integers/README.md) (#1331), and the type a
literal takes with nothing expected is
[literal-types](../literal-types/README.md) (#1598).

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was IEEE arithmetic rounded to nearest in each format,
with Python's printing. The probes kept both, and added how each format
prints, the three ways a value reaches a narrow format, and what a literal
past a format's largest value becomes.

1. **The types.** `Float64`, `Float32`, `Float16` and `BFloat16`, and the
   four FP8 formats `Float8_e4m3fn`, `Float8_e4m3fnuz`, `Float8_e5m2` and
   `Float8_e5m2fnuz`, are binary floating-point formats with signed zero,
   subnormals and NaN. `Float64`, `Float32`, `Float16`, `BFloat16` and
   `Float8_e5m2` have infinities; the `fn` and `fnuz` formats have none,
   and the `fnuz` ones have no negative zero (`-0.0` is `0.0`). Their
   largest finite values are `T.max_finite` (`p_members`); `T.max` and
   `T.min` are the infinities. `Scalar[DType.float64]` and
   `SIMD[DType.float32, 1]` are `Float64` and `Float32`
   (`m_ann_scalar_spelling`). A scalar has one lane, `x[0]` (`x_lane0`).

2. **Float literals.** A float literal is digits with a `.`, an exponent,
   or both: `1.5`, `1.`, `.5`, `00.5`, `1e3`, `1E-3`, `2.5e+1`, with `_`
   anywhere after the first digit, even before the `.` or in the exponent
   (`l_forms`, `l_form_*`). `1e` with no exponent digit and a hexadecimal
   float are syntax errors (`tests/parse/floats.cases.json`). The literal's
   value is the exact decimal, and arithmetic on literals is exact:
   `0.1 + 0.2 == 0.3` holds and prints `0.3`, `1e300 * 1e10 / 1e10` is
   `1e+300`, and `7 / 2` of two integer literals is the float literal 3.5
   (`l_exact`, `l_int_truediv`, `l_mixed_lit`, `l_pow_lit`). Division by
   a literal zero, `/` or `//`, gives NaN (`l_exact_zero_*`). With
   nothing expected, a float literal becomes the nearest `Float64`:
   `1e309` is `inf` and `1e-400` is `0.0` (`l_overflow*`, `l_underflow`,
   `l_var_type`).

3. **A literal given a narrow type.** A float literal given a type, by a
   constructor, an annotation or an argument, is rounded from its exact
   value to the nearest value of the format, ties to even, subnormals
   included, as if the exponent had no upper bound (`p_T`,
   `v_literal_round`). The result is then written in the format's bits
   with the exponent field capped at all ones, and read back as the format
   reads those bits (`o_lit_T`, `o_ann_T`):
   - a result one binade past the top keeps its significand bits there:
     `Float16(98304.0)` and `Float32(3.5e38)` are NaN, and
     `Float8_e4m3fn(480.0)` is NaN, all ones being its NaN;
   - a result exactly at the binade's start, or larger, has significand
     zero there: infinity in the formats that have one
     (`Float16(65520.0)`, `Float16(1e6)`), 256 in `Float8_e4m3fn`, 128 in
     `Float8_e4m3fnuz` and 32768 in `Float8_e5m2fnuz`.

   An integer literal given a float type rounds the same way, but a value
   past the largest finite one becomes infinity, which is NaN in the
   formats that have none (`o_intlit_T`, `m_ann_int_lit`).

4. **Arithmetic.** On values, `+`, `-`, `*` and `/` round the exact result
   to the operands' format, as IEEE 754 does: a zero divisor gives a signed
   infinity or NaN (`a_add_T`, `p_special_T`, `c_const_T`, `k_aug`,
   `k_loop`). A product that is then added rounds first
   (`o_sum_of_product`), in builds with `--fp-mode contract=off`
   ([why](../../../docs/decisions/semantics-numbers.md#one-rounding-or-two)).
   `a // b` is the floor of the rounded quotient. `a % b` starts from
   `r = a - b * trunc(a / b)`, with the quotient, the product and the
   difference each rounded, and is `r`, or `r + b` rounded when `r` is not
   zero and has the other sign than `b` (`a_mod_T`). So `5.3 % -0.7` is
   -0.2999999999999996, where `a - b * (a // b)` is
   -0.2999999999999998. `0.0 // -3.0` is `-0.0`, `1.0 // 0.0` is `inf` and
   `1.0 % 0.0` is NaN (`a_div_T`). `a ** n` with an `Int` exponent
   multiplies, rounding each product, and a negative exponent is the
   reciprocal (`a_pow_T`, `m_f64_int_pow`); a float exponent rounds
   the products in its logarithm before the sums, and follows D-0027 and
   D-0028 (`m_pow_f64_lit`, `m_pow_f16_parity`). Comparisons are
   IEEE's: NaN equals nothing, `-0.0 == 0.0` (`a_cmp_T`). A value is true
   when it is not zero, NaN included (`b_truth`, `b_truth_lit`).

5. **Printing.** A value prints as Python prints a float: the shortest
   decimal that reads back to it, in positional form when its exponent is
   between -4 and 15, else as `1e+16` or `1e-05`, and `inf`, `-inf`,
   `nan`, `-0.0`. "Reads back" is in `Float64` for `Float64` and the four
   FP8 formats, and in `Float32` for `Float32`, `Float16` and `BFloat16`:
   `Float16(0.1)` prints `0.099975586` and `Float8_e5m2(1e-4)` prints
   `0.0001068115234375` (`p_T`, `v_widen`). A list prints its elements
   the same way (`k_list`).

6. **One type per operation.** Two float types, or a float type beside an
   integer type or `Bool`, are `typeMismatch` (`m_f32_f64`, `m_f64_f32_eq`,
   `m_f16_bf16`, `m_f64_int`, `m_int_f64`, `m_f64_i8`, `m_f64_bool`). An
   integer literal beside a float takes the float's type
   (`m_f64_int_lit`); a float literal beside an integer, or a float
   literal given an integer type, even `2.0`, is `violatedConstraint`
   (`m_int_float_lit*`, `m_i8_float_lit`, `m_ann_*float_lit_to_int`,
   `k_ternary_var`). `&`, `|`, `^`, `~` and shifts of a float, `**` of two
   float types and a float range with no step are `violatedConstraint`
   (`m_f64_bitand`, `m_f64_invert`, `m_f64_shift`, `m_pow_f32_f64`,
   `r_float_nostep`, `r_float_end`).

   With a step, a range of `Float64`, `Float32`, `Float16` or `BFloat16`
   has `ceil((end - start) / step)` elements, with both operations rounded
   to the type, and none for a zero step (`r_float_step`, `r_count`). Each
   element is `start + i * step`, rounded once (`r_fused`). The bounds have
   one type, as for integers (`r_step_int_first`, `r_two_types`). `next`
   leaves `start` alone and counts in `idx`, and `len` is 0 (`r_live`). A
   subscript rounds the product and then the sum (`r_float_index`).
   An FP8 range, and a `List` from a float range, are
   `violatedConstraint` (`r_fp8`, `r_list`).

7. **Conversions.** No value converts implicitly to another float type or
   from an integer type (`m_ann_*`, `m_arg_*`, `l_var_type_f32`). Written
   as a call, `T(x)` rounds to nearest, ties to even (`v_from_int`,
   `v_widen`, `v_between`, `v_bf16_local`), and so does `cast`. A
   `Float64` or an `Int64` that only the running program knows rounds
   **twice** on its way to `BFloat16`, first to `Float32`, though a constant
   rounds once (`v_bf16_run_time`, `v_bf16_run_int`, `v_bf16_vector`,
   `v_bf16_constant`); `Float16` always rounds once (`v_f16_run_time`). For a
   float it is the compiler bug of
   [D-0030](../../../docs/conformance/decision-log-d0030.md), and the model rounds
   once. For an integer it is a likely one, with the draft
   [issue-2508-bfloat16-integers.json](../../../docs/conformance/compiler-bugs/issue-2508-bfloat16-integers.json).
   Narrowing a run-time value
   past the largest finite value gives infinity in `Float32`, `Float16`
   and `BFloat16`, and saturates in the four FP8 formats: 448, 240 or
   57344 with its sign, infinity included (`o_rt_T`). A float converted to
   an integer type truncates toward zero (`v_to_int`, `v_to_int_ranges`,
   `v_cast_method`); a value outside the type, or NaN, is outside the
   subset when it is evaluated (ruling of 2026-12-16), and a conversion
   that does not run does nothing (`v_to_int_branch`).

8. **The special formats.** `Float8_e8m0fnu` holds powers of two; from a
   `Float32` it rounds up and prints as `2**k` (`s_e8m0_via_f32`,
   `n_use_Float8_e8m0fnu`). A decimal literal for one is read as another
   number from one build to the next (D-0029), so no probe has it.
   `Float4_e2m1fn` converts to and from `Float32` and compares
   (`s_f4_roundtrip`). Neither adds, nor takes `//`
   or `min` or `max`: `violatedConstraint` (`s_e8m0_add`, `s_f4_add`,
   `s_f4_floordiv`, `s_f4_min`, `mf_1`, `mf_2`). Printing a `Float4_e2m1fn` is "conversion
   from 'f4e2m1fn' to 'f32' is not implemented" (`s_f4_print`,
   `n_use_Float4_e2m1fn`), which the human ruled `unsupportedConversion`
   on 2026-12-16; the model has no such class yet, so the diagnostic has
   none in `diagnostics.json`, and a model rejection agrees with it.

9. **In other constructs.** Fields, list elements, appends, `+=` and the
   order of evaluation keep the rules above (`k_*`). A list or conditional
   expression of an integer literal and a float literal is an ambiguous
   merge (`k_list_infer`, `k_ternary`; literal-types rule 3).

10. **The prelude names.** Each floating type works as an annotation and
    as `List`'s element type (`n_use_T`): these are the float names of the
    error-classes folder's prelude probes.

## The model

The model agrees with 177 of the 189 probes. This folder's own
`behind.json` lists the other 12. Three are under #177, where the compiler
rounds twice on the way to `BFloat16` and the model once: `v_bf16_run_time` and
`v_bf16_vector`, as D-0030 rules, and `v_bf16_run_int`, to which the human
extended D-0030 on 2026-12-30. The other nine are under #2501 and wait on:

- `abs` and `round` of the special formats (`mf_5`, `mf_6`, `mf_7`), which it lacks;
- the powers of the four FP8 formats (`a_pow_T`) where rounding once and
  rounding through a wider type differ, which the model leaves outside the
  subset when the running program computes them (D-0027);
- a large literal power of an FP8 format, which gives the largest value
  (`p_large_literal_pow_Float8_e4m3fn`), where the model gives NaN;
- `n_use_Float4_e2m1fn`, a conversion that the compiler's backend lacks.

## The programs left out

These programs are not recorded, since their result at `-O0` differs
from the default build's; they are kept in the project files under
`numbers/left-out/floats/`.

- FP8 comparisons, `//` and `%` on run-time values (`a_cmp_T`, `a_div_T`
  of the four FP8 formats): the default build runs them and `-O0` fails
  in the backend. The question asked on #1028 on 2026-12-14 (model them as
  on constants) has no ruling of its own; the model leaves them outside
  the subset when it evaluates them, as the ruling of 2026-12-20 has it
  for settings that disagree. The draft report, dropped as Modular
  documents the limit, is
  [issue-1028-float8-compare.json](../../../docs/conformance/compiler-bugs/issue-1028-float8-compare.json).
- FP8 arithmetic past the largest finite value at run time (`o_arith_T`,
  `p_special_T` of the FP8 formats): `-O0` saturates, the default build
  gives infinity or NaN. The draft report is
  [issue-1028-float8-overflow.json](../../../docs/conformance/compiler-bugs/issue-1028-float8-overflow.json).
- `Float8_e8m0fnu` from a decimal literal, printed (D-0029).
- A float converted to an integer type out of its range, or NaN (the
  ruling of 2026-12-16). A range over floats with that many elements is
  one.

## Probes

- `p_T`, `p_special_T`, `p_members`: printing each format.
- `a_add_T`, `a_div_T`, `a_mod_T`, `a_cmp_T`, `a_pow_T`, `c_const_T`: the
  operators.
- `o_lit_T`, `o_ann_T`, `o_intlit_T`, `o_rt_T`, `o_arith_T`: values past
  the largest finite one.
- `v_*`: conversions. `m_*`: operands of two types. `l_*`: literals.
- `s_*`: the special formats. `b_*`, `r_*`, `k_*`, `x_*`, `n_use_*`:
  truth, ranges, other constructs, the lane and the prelude names.

The programs were generated by a throwaway script, kept in the project
files under `numbers/`, with checks that the rule predicts every `p_`,
`o_lit_`, `a_add_` and `a_div_` result.
