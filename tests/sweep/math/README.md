# Feature: std.math

Part of the feature "everyday functions" (#1824) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
whose main page is [functions](../functions/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. The
last point says what no rule covers yet.

1. **Names.** They must be imported: `from std.math import sqrt`, or
   `import std.math`, or `from std import math` (`ma_modimp_noimp`,
   `ma_modimp2_noimp`). Without the import, `sqrt(2.0)` is
   `unknownVariable` (`ma_noimport_noimp`, `ma_noimport2_noimp`). A name
   that the file declares too is `duplicate`.
2. **Types.** The result has the type of the argument. An integer literal
   is an `Int` (`ma_sqrt_lit`, `ma_floor`). Two arguments have one type.
   - `sqrt`, `floor`, `ceil`, `trunc`, `fma`, `clamp` and `ceildiv` take
     integers and floats. `sqrt` of a string, a `Bool`, a list or a struct
     is `typeMismatch` (`ma_str`, `ma_bool`, `ma_list`, `ma_struct`).
     A struct can have `floor`, `ceil` and `trunc` of its own, through the
     traits `Floorable`, `Ceilable` and `Truncable` (`ma_floordunder`).
   - `exp`, `log`, `sin` and the like take floats alone; an integer, a
     literal too, is `noMatchingInit` (`ma_exp_int`, `ma_exp_intv`).
   - A wrong number of arguments or keyword is `arityMismatch`
     (`ma_two`, `ma_none`, `ma_kw`, `ms_z2`).
   - The parameters are `x` (`sqrt`, `modf`, `frexp`), `value` (`floor`,
     `ceil`, `trunc`), `val` (`isnan`, `isinf`, `isfinite`), `x` and `y`
     (`remainder`), `magnitude` and `sign` (`copysign`), `a`, `b` and `c`
     (`fma`), `val`, `lower_bound` and `upper_bound` (`clamp`), `numerator`
     and `denominator` (`ceildiv`), `value` and `alignment` (`align_up`,
     `align_down`), `a` and `b` (`isclose`), `x` and `exp` (`ldexp`), `n`
     (`factorial`), and `n` and `k` (`comb`, `perm`). `gcd` and `lcm` take no
     keyword (`nm_m0` to `nm_m12`).
   - An argument that is no number, or a later one that does not convert to
     the type of the first, is `typeMismatch` (`ms_cs6`, `ms_y0`). For
     `ceildiv`, `gcd` and `lcm`, which have several declarations, it is
     `noMatchingInit` (`ms_y8`, `ms_z8`).
   - `remainder`, `frexp` and `ldexp` need floats, and `align_up` and
     `align_down` integers. Numbers of the other kind are
     `violatedConstraint` (`ms_rm0`, `ms_al0`, `ms_ld2`).
3. **Exact functions of floats.** `sqrt` and `fma` are rounded once
   (`ma_sqrt`, `ma_fma`); `floor`, `ceil`, `trunc`, `copysign` and
   `remainder` are exact (`ma_floor`, `ma_copysign`, `ma_rem`), the last
   with the nearest whole quotient, the even one from the middle.
   `copysign` takes integers too, among which 0 is positive (`ms_cs*`).
   `ceildiv(x, y)` is `ceil(x / y)` (`ma_ceildiv`).
4. **`clamp(v, lo, hi)`** is `max(min(v, hi), lo)`, for integers and
   floats, so `lo` wins when the bounds are the wrong way round, and a NaN
   becomes `hi` (`ma_clampf`, `ma_clampi`, `ma_clamp_v`).
5. **`isclose(x, y)`** is true when `x == y`, or when both are finite and
   `abs(x - y) <= max(atol, rtol * max(abs(x), abs(y)))`, with `atol` 1e-8
   and `rtol` 1e-5 unless given (`ma_isclose`, `nm_m13`, `nm_m14`). Both are
   `Float64`, whatever the type of the numbers (`nm_i0`, `nm_i1`), and the
   comparison is in the type of the numbers (`nm_ib`). Two NaNs are close with
   `equal_nan=True` (`nm_m19`). The three are given by keyword only
   (`nm_m15`).
6. **Integers.** All of them wrap.
   - `sqrt` is the whole root, rounded down, and 0 for a negative number
     (`ma_sqrt_int`, `ma_sqrt_int_neg`). The number is read as an `Int`, so
     the root of the largest `UInt64` is 0 (`mf_sq`).
   - `ceildiv(x, y)` is `-(x // -y)`, and 0 for `y == 0` (`cd`,
     `ma_ceildiv_v`).
   - `gcd` of two or more numbers is not negative, and `gcd(0, 0)` is 0
     (`ma_gcd`). It takes one number, which it gives back even if negative
     (`ma_gcd_many`, reported as `modular/modular#8148`), several, or a
     list, an array or a view, but no list literal (`ma_gcd_list`, `ma_gcd_arr`,
     `fl_gcd_views`). `lcm` takes
     the same (`ma_lcm`). Without an argument, `gcd()` is 0 and `lcm()` is 1
     (`me_gcdn`, `ms_z0`).
   - `factorial(n)` is right from 0 to 20 (`ma_fact`). `comb(n, k)` and
     `perm(n, k)` count the choices without and with order, `perm(n)` is
     `n!`, and both are 0 for `k > n` (`ma_comb`, `ma_perm2`, `ma_comb_neg`,
     `ma_perm_over`).
   - `align_up` and `align_down` go to a multiple (`ma_align`).
7. **Parts of a float.** `modf` gives the whole part and the rest
   (`ma_modf`), `frexp` a fraction from 0.5 up to 1 and an exponent, a
   float too (`ma_frexp`), `ldexp(x, n)` is `x * 2 ** n` (`ma_ldexp`).
   `isnan`, `isinf`, `isfinite`, `inf` and `nan` are what they say
   (`ma_isnan`, `ma_inf`). `pi`, `tau` and `e` are float literals
   (`ma_consts`, `ma_const_ty`). They cannot change (`me_pix`, `me_pi_plus`,
   `me_pi_mut`, `me_pi_late`), and a variable or a parameter of that name
   hides them (`me_pi_other`, `me_e_named`).
8. **`exp` and `log`** are the two halves of a power with a fractional
   exponent (`FloatPower` in the model), with the same steps and roundings. In
   half precision they are computed in single precision. They take floats alone: an integer is `noMatchingInit` for `exp`
   and `violatedConstraint` for `log`, as for `sin` and `cos` (`ma_e_int*`).
9. **`sin` and `cos`** come from the C library of the machine. Their result is
   the float nearest to the true value, but for true values close to the middle
   of two floats: the largest error was 0.516 units of the last place in 2.9
   million doubles, and 0.56 in single precision. In half precision they are
   computed in single precision. So the result is certain when the true value
   is further from the middle than that, for about 94 of 100 doubles and 86 of
   100 singles.
   - For a single from -120 to 120 the steps themselves are known. The number
     is taken modulo half of pi in double precision, a polynomial gives the
     result there, and that is rounded once. This gave every digit of the
     library's result on all 2,246,049,792 singles from 0 to 120, with fused
     operations and without, but for 17 for which these two differ
     (`ms_sine32`).
10. **Open: the last digits of the other functions.** `log10`, `tan`, `atan`,
   `cbrt`, `log1p`, `expm1`, `sinh`, `cosh`, `tanh`, `hypot`, `atan2`, `exp2`
   and `log2` are close to the true value, but not always the float nearest to
   it, so nothing short of the library's own steps predicts every digit.
   `ma_exact` holds arguments whose result is exact. The table gives the largest
   error on 900 random arguments each, in units of the last place.

   | Function | Largest error |
   | --- | --- |
   | `log10`, `tan`, `atan`, `cbrt`, `log1p`, `expm1` | under 0.9 |
   | `sinh`, `cosh` | about 1 |
   | `tanh` | 2.3 |
   | `exp2` | 359 |
   | `log2` | right to about 9 digits (`modular/modular#7095`) |

   Where the true value is a number of the type, the result is that number
   (`ma_exact`, `mk_powers`): `exp2` of a whole number whose power is no subnormal
   number, `log2` of a power of 2, `log10` of a power of 10 from 1 on, `cbrt` of a
   cube, and `hypot` of two sides of a right triangle with whole sides. The
   angles of the axes and halfway between them are the numbers nearest to the
   multiples of pi / 4, with the sign of a zero telling the side
   (`mk_angles`). So are the limits at zero and infinity, and NaN outside of
   what the function takes (`mk_limits`, `mk_nans`). Five results are not:
   - `tanh(nan)` is 1.0 and `exp2(nan)` is `inf`;
   - in `Float32`, `exp2` takes a number above 126 as 126 and one below -126 as
     -126, so `exp2(Float32(10000))` is finite, and `acos` takes one above 1 or a
     NaN as 1;
   - `log2` of a subnormal number is a NaN.

   All take floats alone, and an integer is `violatedConstraint` (`mk_int`,
   `mk_pair_int`). The parameter is `x`; those of `atan2` are `y` and `x`, and
   those of `hypot` have no names worth using, `arg0` and `arg1` (`mk_name`,
   `mk_pair_name`, `mk_convert`).

11. **At compile time** `sqrt` gives the same digits (`ct_sqrt_lanes`), but an argument
    that is infinite, NaN or negative is `failedEvaluation`, where a run gives infinity or
    NaN (`ct_sqrt_inf`, `ct_sqrt_nan`, `ct_sqrt_negative`). `sqrt` and `copysign` of a vector are
    rejected when all lanes of the result are equal and it is used (`ct_*_same_lanes`). The probes
    of complex numbers found both (#2507), and the human ruled both compiler bugs on 2026-12-30: the
    model is to give the results of a run
    ([constant-sqrt](../../../docs/conformance/compiler-bugs/issue-2507-constant-sqrt.json),
    [constant-lanes](../../../docs/conformance/compiler-bugs/issue-2507-constant-lanes.json)).
    It does so for the second, and has the first as the compiler does until the decision log has
    its entry.

## In the model

The model follows points 1 to 9, and point 10 where the result is a number that the
rule gives. Any other result there ends the run outside the subset, and so do the
five that are wrong. Where point 9 leaves the last digit of a sine
open, the program is outside it. It does not have a function of `std.math` used as a value, or a
struct with a `floor` of its own. Where a result is not recorded because it is not predictable, such as
`factorial(21)`, the model ends the program.

## Predictions

Points 8 and 9: `exp` and `log` were right on 20,007 doubles, 20,007 singles and
all 65,536 half precision numbers each. The sine rule gave the digits of the
compiler on 20,000 doubles, 20,000 singles and all half precision numbers.

1,200 random floats for each function of one argument in point 3, and 900
to 1,500 pairs for each function of two arguments in points 3 to 6, were
compared with exact arithmetic in Python: all right, except that 429 of 900
rejected the first guess for `clamp`, `min(max(v, lo), hi)`. The corrected
rule was checked on integers and on the floats of `ma_clampf`.

## Not recorded

- `factorial` below 0 or above 20 gives whatever lies beside its table
  (`modular/modular#6837`).
- `clamp(-0.0, 0.0, 1.0)`: the sign of the zero depends on the optimization
  level.
- `perm` of negative numbers, whose result depends on the optimization
  level.
- `gcd(2, y)` for a large odd `y`, whose time grows with `y`: a likely bug,
  [issue-1824-gcd.json](../../../docs/conformance/compiler-bugs/issue-1824-gcd.json).
- `exp`, `log` and the others of point 8 where the result is not exact.
- `sin` and `cos` of a `Float64` where point 9 leaves the last digit open, as for
  131.2944: the C library of the machine gives it.
- Errors that have no class yet:

  | Program | The compiler's first error |
  | --- | --- |
  | `isclose(1, 1)` | `function instantiation failed: constraint failed: isclose only supports floating-point types` |
  | `import math`, `from math import sqrt` | `unable to locate module 'math'` |
