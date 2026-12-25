# Feature: functions of numbers on vectors

A part of the feature *SIMD vectors* (#1813) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
functions of `std.math` and `std.bit`, `round` to a number of digits, and the
hash, called on a vector of more than one lane. What they do with a number is
in [math](../math/README.md) (#1824), [bits](../bits/README.md) (#1906) and
[dict](../dict/README.md) (#1770), what else a vector does in
[simd](../simd/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "each lane is the scalar", and it held for every function that
takes a vector. The probes added which functions take none, which numbers each
function rejects and when, and how the hash groups the lanes.

1. **Lane by lane.** A function of numbers gives in lane `i` what it gives for
   the numbers in lane `i` of its arguments, with the same digits, for vectors
   of any length and in functions whose parameters are the type and the length
   (`mv_*`, `vb_*`, `e_big`, `mv_param`, `mv_dt`). So `isnan`, `isinf`,
   `isfinite` and `isclose` give a vector of bools (`mv_isnan`, `mv_isclose`,
   `e_isnan_any`), and `modf` and `frexp` a tuple of two vectors (`mv_modf`,
   `mv_frexp`).
2. **Arguments.** The first gives the type. A later one is a vector of that
   type, or a literal or a scalar that fills one, as in an assignment
   (`mv_clamp`, `mv_copysign_s`, `mv_ceildiv_s`, `e_align_s`). A first argument
   that is a number takes no vector after it (`mv_mix_s`, `mv_mix_l`).
   - The exponents of `ldexp` are a vector of `int32` (`mv_ldexp`,
     `mv_ldexp_s`, `e_ldexp_i`).
   - `atol` and `rtol` of `isclose`, the digits of `round` and the count of
     `rotate_bits_left` are one number for all lanes (`mv_isclose2`,
     `mv_round2`, `vb_rot`).
   - Another type or length is `typeMismatch`, for `ceildiv` `noMatchingInit`
     (`mv_mix`, `e_ceildiv_mix`, `e_ceildiv_l`), as for numbers.
   - The arguments are evaluated in order, once, and a variable is read after
     the calls beside it (`e_order`, `e_late`).
3. **No vector** is taken by `gcd` (`noMatchingInit`: `mv_gcd`, `e_gcd2`), nor
   by `factorial`, `comb` and `log2_ceil` (`typeMismatch`: `mv_fact`, `mv_comb`,
   `e_fact2`, `vb_log2c`).
4. **Lanes that a function does not take.** Bools are taken by `sqrt`, `floor`,
   `ceil`, `trunc`, `clamp`, `isnan`, `isinf` and `isfinite` alone, as a
   `Scalar[DType.bool]` is (`sb_*`, `mv_sqrt_b`, `mv_floor_b`).
   - `exp` of anything but floats is `noMatchingInit` (`mv_exp_i`, `sb_exp`).
   - `log`, `sin`, `cos`, `remainder`, `frexp`, `ldexp`, `align_up` and
     `align_down` are `violatedConstraint` among the type errors, also in a
     function that nothing calls (`mv_log_i`, `mv_sin_i`, `e_unused2`,
     `e_scalar_kind`, `e_align_f`).
   - `ceildiv`, `copysign`, `modf`, `fma`, `round`, `isclose` and the functions
     of `std.bit` are `violatedConstraint` where the function that calls them is
     instantiated (`sb_ceildiv`, `sb_round`, `e_isclose_i`, `vb_pop_f`).
5. **The hash.** With the steps of point 9 of the
   [dictionaries](../dict/README.md): the lanes go two at a time, from lane 0.
   Two lanes of up to 64 bits are two words taken at once, without sign
   extension; a lane of 128 or 256 bits is taken as that number is (`h_v`,
   `h_f`, `h_b`, `h_w`, `h_big`). `-0.0` counts as `0.0` (`h_f`). A vector is a
   key, and a field or an element of a hashed value gives its lanes in the same
   way (`h_dict`, `h_field`, `h_list`).

## In the model

The model agrees with every probe. A sine or a cosine whose last digit is open
([math](../math/README.md), point 9) ends the program for a vector as for a
number. `e_len3` has no class: its message states a condition of the library, and
the model gives `violatedConstraint`.

## Predictions

A script computed the hashes from point 5, and all were right. The model computes
the other results from the function on each number.
