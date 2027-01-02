# Feature: number helpers of `std.math` and its neighbours

The probes of #2513, steps 1 to 3 of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They cover `iota`, `mulhi`, `mulwide`, `ulp`, `logb`, `scalb` and `recip` of `std.math`, `polynomial_evaluate`, the
functions of `std.math.uutils`, `is_negative` and `splat` of `std.bit.mask`, `FastDiv` of `std.utils.fast_div`, and the
constant `log2e`. Numbers ([numerics](../numerics/README.md)), vectors ([simd](../simd/README.md)) and the other
functions of `std.math` ([math](../math/README.md)) are settled features that the probes combine them with.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "each does to every lane what its name says, rounded once". It held but for long lists
of floating-point numbers (point 1) and for `FastDiv` with 8 or 16 bits (point 7).

1. **`iota`** counts up from `offset`, which is 0 without one.
   - `iota[dt, n](x)` is a vector whose lane `i` is `Scalar[dt](i) + x`, wrapped or rounded in `dt` (`i_int8` and the
     like, `i_wrap`, `i_half`). One lane is `x` itself, so it keeps the sign of a zero (`i_minus_zero*`). `n` must be a number of
     lanes that a vector can have: no class covers the errors for 0, 3 and -4 (`i_zero_width`, `i_three`,
     `i_width_negative`). Only the brackets give `n`, and `x` may give `dt` (`i_no_width`, `i_infer_type`, `i_width_infer`).
   - `iota(xs, x)` writes into a list, an array, a slice or a span that can change, and `iota(p, n, x)` to `n` places from the
     pointer `p` on; an `n` below 1 writes nothing (`i_list*`, `i_slice`, `i_array`, `i_pointer*`). Here `x` is an `Int`.
   - **In memory it works in blocks.** With `w = simd_width_of[dt]()`, each full block of `w` elements from the first one on gets
     `Scalar[dt](j) + Scalar[dt](b + x)` for its first index `b` and `j` from 0 to `w - 1`, and the rest gets
     `Scalar[dt](i + x)`. That only makes a difference for floating-point numbers that are too large to be exact
     (`i_chunks_*`, `i_long_*`). These probes ask for `simd_width_of`, so that they are built for the plain
     processor of the model ([semantics-build.md](../../../docs/decisions/semantics-build.md)).
   - `DType.bool` is a `violatedConstraint` (`i_bool`, `i_list_scalar_bool`). Elements that are no `Scalar` and a first argument
     that cannot change are `noMatchingInit` (`i_list_bool`, `i_list_string`, `i_immutable`).
2. **`mulwide(a, b)`** is the whole product, in the type of twice the width, and **`mulhi(a, b)`** its higher half.
   `mulwide` takes two `UInt32` or two `Int32`, and `mulhi` also two `UInt64` or two `Int64` (`m_hi_*`, `m_wide_*`). One literal
   converts to the type of the other argument (`m_second_literal`), two are an `ambiguousCall` (`m_literals`). Every
   other type and every vector is `noMatchingInit` (`m_int`, `m_i16`, `m_mixed`, `m_vector`).
3. **The parts of floating-point numbers**, lane by lane.
   - `ulp(x)` is the distance from `|x|` to the next number up, and for the largest number that to the one below. At 0 it is the
     smallest number above 0. An infinity gives infinity and a NaN a NaN (`u_values*`, `u_nan`, `u_powers`). Only
     `Float32` and `Float64` have it: others are `violatedConstraint` once the function is instantiated (`u_float16`).
   - `logb(x)` is the exponent of `|x|`, counted for numbers below the normal ones as if they were normal. It is negative
     infinity at 0 and infinity at an infinity (`b_*`).
   - `scalb(x, n)` is `x * 2**n`, rounded once (`s_values*`, `s_subnormal`, `s_exact*`). `n` has the type of `x`. It is a NaN when `n` has a
     fraction, and at infinite `n` what the product is in the limit, a NaN for `0 * inf` and `inf * 0`
     (`s_fraction`, `s_infinite*`).
   - `recip(x)` is `1 / x` (`r_*`).
   - Whole numbers are a `violatedConstraint` at the call, or for `recip` once it is instantiated (`u_int`, `b_int`, `s_int`,
     `r_int`). A `Bool` or a text is `typeMismatch` (`r_bool`, `u_string`).
4. **`polynomial_evaluate[c](x)`** starts with the last coefficient and for each one before it computes
   `result * x + c[i]` with one rounding (`p_length_*`, `p_fused*`). The coefficients are a list, an array or a literal in
   brackets that is known at compile time (`p_plain`, `p_array`, `p_variable`), and `x` has their type (`p_mixed_*`). It works for
   whole numbers (`p_int`). No coefficient is a `violatedConstraint` (`p_empty`).
5. **`std.math.uutils`** reads an `Int` as the number without a sign that has its bits, and gives an `Int`:
   `ufloordiv`, `uceildiv`, the pair `udivmod`, and `ualign_up` and `ualign_down` to a multiple (`n_*`). So
   `ualign_up(-5, 8)` is 0. `umod` takes numbers or vectors of any integer type (`n_umod*`). An `UInt` or an `Int32` is
   `typeMismatch` for all but `umod` (`n_ufloordiv_uint`).
6. **Masks.** `is_negative(x)` is -1, which has all bits set, where a lane of `x` is below 0, and else 0. It takes integers with a
   sign (`g_uint8`, `g_float`, `g_bool`). `splat(b)` is the `Int` -1 or 0, and `splat[dt](m)` the same for each lane of a mask, which is the
   largest number of a type without a sign, `-1.0` and `True` (`g_splat_*`).
7. **`FastDiv[dt](d)`** is a divisor: `x / q` and `x % q` take a number of the type `q.uint_type`, which has the width of `dt` and no
   sign (`f_type_*`). Types of more than 64 bits are a `violatedConstraint` (`f_uint128`). `N` is that width.
   - It holds `_div`, which is `d`, `_is_pow2`, and `_log2_shift`, which is `l`, the logarithm of `d` rounded up. For a power of two the other
     fields are 0. Else `_mprime` is the lowest `N` bits of `2**N * (2**l - d) // d + 1`, `_sh1` is 1 and `_sh2` is `l - 1`
     (`f_fields*`). All can be read and set (`f_field_set`), and `print` shows them on six lines (`f_print`).
   - For a power of two `x / q` is `x >> l`. Else it is `(t + ((x - t) >> _sh1)) >> _sh2`, where `t` is the higher half of `_mprime * x` with 32 and 64
     bits, **and 0 with 8 and 16 bits**. So the quotient is right with 32 and 64 bits (`f_uint32`, `f_big64`). With 8 and 16 bits it is
     `x >> l`, which is wrong unless `d` is a power of two: `254 / FastDiv[DType.uint8](3)` is 63 (`f_uint8`, `f_big16`).
     `x % q` is `x - (x / q) * d`.
   - It has no `//`, no `==`, no hash and no `divmod`, and `q / x` and `x /= q` are errors (`f_floordiv`, `f_equal`, `f_hash`,
     `f_reverse`, `f_augmented`). `UInt32(9) / q` is `typeMismatch`, since `UInt32` has a `/` of its own; a literal
     and a `Scalar[FastDiv[dt].uint_type]` work (`f_plain_number`, `f_literal`, `f_argument`).
8. **Names.** `std.math` has the functions of points 1 to 3. `polynomial_evaluate` is in `std.math.polynomial`, and `log2e` in
   `std.math.constants`; `std.math.math` offers both too, and `FastDiv` (`x_*`). No class covers a wrong module. All
   of them work at compile time (`k_*`).

Nothing says what a division by zero gives in `std.math.uutils`, nor what a `FastDiv` does whose divisor is 0, negative or
too large for the type. The probes leave these out, and the model stops there, outside the subset.

## Likely compiler bug

One, not ruled yet: the wrong quotients of `FastDiv` with 8 and 16 bits
([issue-2513-fast-div-small-types](../../../docs/conformance/compiler-bugs/issue-2513-fast-div-small-types.json)).
The model gives the same ones.

## Predictions

The model and the compiler print the same lines, about 4,200, for 66 random programs, each with forty random
calls of these functions: all types of numbers of 8 to 64 bits, 1 to 8 lanes, and values from the whole range of each type.
One of them showed that one lane of `iota` is `x` itself.

## Probes

`iota_*` hold point 1, `products` point 2, `floats` point 3, `polynomials` point 4, `unsigned` point 5, `masks` point 6,
`divisions_*` point 7, and `names_*` and `compile_time_*` point 8; `random_*` are random calls. The model agrees with all but
three, which are gaps of other features (#2501): an array as the coefficients (`p_array`), a list literal for an argument that
is written to, where the call has several functions to choose from (`i_list_literal`), and a constant of a
struct whose constructor fails for these parameters (`f_type_big`).
