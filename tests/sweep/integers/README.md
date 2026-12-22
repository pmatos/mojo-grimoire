# Feature: the fixed-width integers and their scalar SIMD spellings

The probes of #1331, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover the fourteen integer types, their arithmetic, conversions,
printing and checks, and the integer literal beside them. The type a
literal takes is [literal-types](../literal-types/README.md) (#1598);
floats are [floats](../floats/README.md) (#1028).

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis was that every operation wraps at the width of its type,
that `//` and `%` follow the sign of the divisor, and that a literal next
to a typed operand takes its type. The probes kept all three, and added
how `**` types a literal base, what `/` does on integers, and where the
run-time result is not the same at `-O0` and at the default level.

1. **The types.** `Int8`, `Int16`, `Int32`, `Int64`, `Int128` and
   `Int256` are signed, in two's complement; `UInt8` to `UInt256` are
   unsigned; `Int` is signed and `UInt` unsigned, both of 64 bits. Their
   values are the integers of their range: `T.min` and `T.max` give the
   bounds (`p_members`; `Int.MAX`, `Int.MIN` and `UInt.MAX` for the two
   word types, `p_members_int`). `Byte` is `UInt8`, and
   `Scalar[DType.int8]` and `SIMD[DType.int8, 1]` are `Int8`, and so on
   for each width: they mix with no conversion (`s_scalar`, `s_byte`,
   `m_byte_u8`, `m_scalar_i8`, `m_ann_i8_to_scalar`). `Int64` and `Int`
   are two types, and so are `UInt64` and `UInt`.

2. **Wrapping.** Each operator computes the mathematical result from the
   operands' values and reduces it modulo 2^w into the type of width w:
   `+`, `-`, `*`, unary `-` and `+`, `~`, `&`, `|`, `^`, `<<`, `>>`,
   `**` and `//` (`a_add_*`, `a_bit_*`, `a_shift_*`, `a_pow_*`,
   `c_const_*`, `k_aug_*`, `k_loop`). So a shift right of a negative value
   fills with ones, and `-T.min` is `T.min`. Constant operands give the
   same results as run-time ones (`c_const_*`). The shift counts are those
   of the ruling of 2026-12-13: a count below 0 or at least w, when it is
   evaluated, is outside the subset, and no probe holds one.

3. **Division.** `a // b` is the floor of a/b, and `a % b` is
   `a - (a // b) * b`, which has the sign of `b` (`a_div_*`). A zero
   divisor gives 0 for both, at run time and on constants
   (`z_zero_*`, `z_const_zero_*`, `z_list_zero_*`). `T.min // -1` is
   `T.min` and `T.min % -1` is 0 on constants at every width
   (`c_mindiv_*`), and at run time where every build agrees: the quotient
   of `Int8`, `Int16`, `Int32`, `Int128` and `Int256` read from
   parameters (`z_mindiv_*`), of the three narrow ones read from a list
   (`z_mindiv_list_*`), and the remainder of `Int128` and `Int256`
   (`z_minmod_Int128`, `z_minmod_Int256`, `z_minmod_list_Int128`). In
   every other run-time case the builds disagree (see the programs left
   out below), so under the ruling of 2026-12-20 on #1331 the case is
   outside the subset when it is evaluated.

   `a / b` on integers truncates toward zero and keeps the type:
   `Int8(-7) / 2` is -3 where `//` gives -4 (`m_truediv_signs`,
   `m_truediv_u8`, `m_i8_truediv`, `m_int_truediv`). A zero divisor, or
   `T.min / -1`, is not the same at `-O0` and is left out.

4. **Powers.** `a ** n` with `n >= 0` is a^n reduced modulo 2^w, and
   `a ** 0` is 1, `0 ** 0` included (`a_pow_*`). The exponent may have any
   integer type, and the result has the base's type (`m_pow_exp_types`,
   `m_pow_exp_i16`, `m_i8_pow_int`, `m_int_pow_i8`). A negative exponent
   stops the program at run time, on constants too, with "an integer
   cannot be raised to a negative power" (`e_negpow_*`).

5. **Comparisons and truth.** `==`, `!=`, `<`, `<=`, `>` and `>=` compare
   the values and give a `Bool` (`a_cmp_*`, `b_cmp_type`). A value is true
   when it is not zero, in `if`, `while`, `not` and `Bool(x)` (`b_truth`).
   `a and b` and `a or b` give one of the operands, as Python does:
   `Int8(3) and Int8(0)` is `0` (`b_and_or`).

6. **One type per operation.** The two operands of an operator have the
   same type. Two integer types, an integer type and `Bool`, or an integer
   type and a float type are `typeMismatch`, whichever is on the left,
   `Int64` beside `Int` and `UInt64` beside `UInt` included (`m_i8_i16`,
   `m_i8_int`, `m_int_i8`, `m_u8_i8`, `m_i64_int`, `m_uint_int`,
   `m_u64_uint`, `m_i8_bool`, `m_i8_f64`, `m_i8_i16_eq`, `m_i8_int_lt`,
   `m_i8_shift_int`, `m_aug_i8_int`). The exponent of `**` is the one
   exception (rule 4). A float literal beside an integer is
   `violatedConstraint`, as is a float exponent (`m_i8_pow_float_lit`,
   `m_i8_pow_f32`).

7. **No implicit conversion.** A value of one integer type never becomes
   another integer type, `Bool` or a float implicitly: in an annotation,
   an argument, a return or an append it is `typeMismatch`
   (`m_ann_*`, `m_arg_*`, `m_ret_i8_as_int`, `m_append_int_to_i8`). The
   conversion is written as a call, `T(x)`, and gives x's value reduced
   modulo 2^w into `T`, whatever x's integer type (`v_to_*`,
   `v_explicit_chain`, `v_const_chain`, `s_int64_int`,
   `s_dtype_int_to_int`); `T(True)` is 1 (`m_ctor_from_bool`).

8. **Integer literals.** An integer literal is exact until it gets a type
   (literal-types rule): `print(1 << 64)` is 0 only because `print`
   gives the exact 2^64 the type `Int` (`l_exact_*`). Given a type, by an
   annotation, a constructor, an argument, an element or an assignment,
   the literal's value is reduced modulo 2^w, with no error: `Int8(128)`
   and `var x: Int8 = 300` are -128 and 44 (`l_ctor_*`, `l_ann_*`,
   `l_arg_*`, `l_exact_int8`, `k_list_literal_over`). Beside a typed
   operand, a literal takes that operand's type, on either side, for every
   operator but one (`l_operand_*`): `Int8(7) + 250` is 1. The one is
   `**` with a literal base: the base takes `Int`, so the result is an
   `Int`: with `n: Int8 = 7`, `2 ** n` is 128 (`l_operand_Int8`,
   `m_pow_lit_base_wide`), while `1 << n` is -128.

9. **Printing.** A value prints in decimal, with a minus sign when
   negative (`p_bounds`, `p_string`); a list prints as `[1, -2, 127]`
   (`p_list`).

10. **One lane.** A scalar has one lane: `x[0]` reads it and `x[0] = v`
    writes it (`x_lane0_*`), under D-0009 as extended on 2026-12-16; the
    other indices are that decision's. `Bool` is not subscriptable
    (`x_bool_notalist`, `notAList`).

11. **Boolean scalars.** `Scalar[DType.bool]` is not `Bool`: it converts
    with `Bool(x)`, and `&`, `|`, `^`, `~` and `==` apply to it
    (`b_boolscalar`, `m_boolscalar_and`). Negation is
    `violatedConstraint` (`m_boolscalar_neg`).

12. **Ranges.** The first bound's type is the type of the range's elements
    (`r_u8_wrap`, `r_i8_loop`, `r_u64`, `r_wide`), and a later literal
    takes it, wrapping (`r_mixed`, `r_first_bound`). A literal that comes
    first is an `Int`, so a typed bound after it is `noMatchingInit`, as
    any two types are (`r_literal_first`, `r_mixed_types`). A loop never
    steps past the end, in either direction, and a zero step gives nothing
    (`r_step`); `next` adds the whole step, and a sum that wraps ends the
    range and sets `idx` (`r_live`). A subscript takes an index of any
    integer type and wraps its result to the element type (`r_index`), and
    a float index is `violatedConstraint` (`r_index_float`). `List[T]` is
    built from a range of `T` alone (`r_list`, `r_list_other`), and ranges
    of two types do not mix (`r_assign`). A list literal of one element is
    a bound (`r_literal_list`), and a longer one `noMatchingInit`
    (`r_literal_list2`). The length is exact by D-0008: the compiler's
    wraps in the type, as −1 for `range(Int8(-128), Int8(127))`, so no
    probe holds that.

13. **In other constructs.** Fields, defaults, `mut`
    parameters, list elements, `try` and the order of evaluation keep the
    rules above (`k_*`). In a conditional expression a literal arm takes
    the other arm's type, and two types are `typeMismatch`
    (`k_ternary`, `k_ternary_mixed`).

14. **The prelude names.** Each type, `Byte` and `DType` work as an
    annotation and as `List`'s element type (`n_use_*`): these are the
    numeric names of the error-classes folder's prelude probes
    (`pre_Int8_ann`, `pre_Int8_list`, …). A variable named `Byte` hides the
    type (`n_local_Byte`).

## The model

The model agrees with 315 of the 322 probes. This folder's own
`behind.json` lists the other 7 under #1331, which wait on:

- other features: conditional expressions (`k_ternary`,
  `k_ternary_mixed`), `DType` as a value (`n_use_DType`) and the keyword
  argument of `p_string`;
- a variable named `Byte`, which hides the type in a later annotation as
  any other name of a type does (`n_local_Byte`), and which the model
  ignores there;
- the type of the index into an `Int`: `k[i]` with an `Int64` index is
  `typeMismatch` (`k_int_index_Int64`), and the model accepts it;
- `1 << n` with a count past the width (`m_lit_base_shift`), which is
  outside the subset by the ruling in part 2.

## The programs left out

These programs are not recorded, since their result at `-O0` differs
from the default build's, or is a compiler bug at every level; they are
kept in the project files under
`numbers/left-out/integers/`.

- `T.min // -1` at run time for `Int64` and `Int` (from parameters or a
  list): it aborts at `-O0`. `T.min % -1` at run time for `Int8` to
  `Int64` and `Int`: it aborts at `-O0`. From a list, the quotient of
  `Int128` and `Int256` and the remainder of `Int256` are `T.min` or 0 at
  `-O0` and other numbers by default. Under the
  ruling of 2026-12-20 each such case is outside the subset when it is
  evaluated.
  The draft report, dropped as others reported it, has the next case too:
  [issue-1331-division.json](../../../docs/conformance/compiler-bugs/issue-1331-division.json).
- `a / b` with a zero divisor or `T.min / -1` at run time: it aborts at
  `-O0`.
- The product of two `Scalar[DType.bool]` values: the default build runs
  it and `-O0` rejects it. The human ruled it `violatedConstraint` (#1497,
  2026-12-16). The draft report is
  [issue-1331-bool-product.json](../../../docs/conformance/compiler-bugs/issue-1331-bool-product.json).
- `T.min / d` on two constants, with `d` negative and odd: every level
  gives the quotient the wrong sign, against rule 3. A generated program
  found it (#1793). The draft report is
  [issue-1331-division-sign.json](../../../docs/conformance/compiler-bugs/issue-1331-division-sign.json).

`m_simd1_i8.mojo.held`, `SIMD[DType.int8, 1](100) + Int8(100)` (-56 on
the compiler), is held: the model's printer does not print
`SIMD[DType.int8, 1](...)` back as it reads it, so the suite's round trip
over every program fails on it. It becomes a probe in the change that
fixes the printer.

## Probes

Each program is named by its family and, where it has one, its type.

- `a_add_T`, `a_div_T`, `a_pow_T`, `a_bit_T`, `a_shift_T`, `a_cmp_T`:
  the operators on run-time operands, at the bounds and in between.
- `c_const_T`, `c_mindiv_T`: the same on constant operands.
- `z_*`: zero divisors and `T.min` by -1.
- `e_negpow_*`: negative exponents.
- `v_to_T`, `v_*_chain`: conversions from each integer type.
- `l_*`: integer literals given a type and beside a typed operand.
- `m_*`: operands of two types and implicit conversions.
- `p_*`, `s_*`, `x_*`, `b_*`, `r_*`, `k_*`, `n_use_*`: printing,
  spellings, the lane, truth, ranges, other constructs and the prelude
  names.

The programs were generated by a throwaway script, kept in the project
files under `numbers/`, with the checks that the rule predicts every
`a_`, `c_const_`, `z_`, `l_operand_` and `v_to_` result.
