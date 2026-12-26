# Feature: the functions of std.bit

A part of the feature *low-level library functions* (#1906) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
Its other parts are [atomics](../atomics/README.md) and
[system](../system/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that of C++'s `<bit>`. The probes added what the functions do
with a negative number (point 3).

1. **Names.** They must be imported from `std.bit`; without that a call is
   `unknownVariable` (`noimp`, `noimp2`). The usual forms of `import` all
   work (`modimp`, `modimp2`, `as`, `inner`, `wild`, `twice`), and a function
   of the file with the same name is `duplicate` (`shadow`). A local variable
   hides one (`local`, `local2`).
2. **Types.** Each takes one integer of any width and gives a number **of the
   same type**, the count too (`clz_types`, `restype`, `ret`). So
   `var n: Int = count_leading_zeros(x)` with `x` a `UInt64` is
   `typeMismatch`, and needs `Int(…)` (`restype_2`, `restype2`, `resarith`).
   - An integer literal is an `Int` and wraps to it (`lit`, `biglit`).
   - A float, a literal too, is `violatedConstraint` (`float`, `floatv`), and
     so is a `Scalar[DType.bool]` (`scalarbool`).
     Another type, `Bool` included, is `typeMismatch` (`bool`, `str`,
     `list`, `struct`, `opterr`). A wrong number of arguments or another
     keyword than `val`, which is `x` for the two rotations, is
     `arityMismatch` (`none`, `two`, `kwbad`, `kw`), and is found before the
     type (`twoerr`). So is a parameter (`param`).
   - A vector gives the vector of the results of its lanes (`vec`).
   - A call can stand where a constant must (`ct`, `ctuse`, `ctif`).
3. **Values.** Let `w` be the width of the type, and `u` the bits of `x` read
   as an unsigned number.

   | Function | Result | Probes |
   | --- | --- | --- |
   | `count_leading_zeros(x)` | zeros above the highest 1 of `u`; `w` for 0 | `clz_int`, `clz_types`, `clz_wide` |
   | `count_trailing_zeros(x)` | zeros below the lowest 1 of `u`; `w` for 0 | `ctz_int`, `ctz_types`, `ctz_wide` |
   | `pop_count(x)` | how many bits of `u` are 1 | `others`, `r_pop_count` |
   | `bit_reverse(x)`, `byte_swap(x)` | the bits, or the bytes, in the other order | `byte_swap`, `byte_swap8` |
   | `bit_not(x)` | `~x` | `r_bit_not` |
   | `bit_width(x)` | bits needed for `x`, or for `~x` when `x < 0`, with no sign bit; 0 for 0 | `others`, `r_bit_width` |
   | `log2_floor(x)` | the place of the highest 1; -1 for `x <= 0`, which an unsigned type wraps | `floor`, `r_log2_floor` |
   | `log2_ceil(x)` | the least `n` with `2 ** n >= x`; 0 for `x <= 1` | `floor`, `pow_max`, `r_log2_ceil` |
   | `next_power_of_two(x)` | the least power of 2 not below `x`; 1 for `x <= 1` | `pow`, `pow_max` |
   | `prev_power_of_two(x)` | the greatest power of 2 not above `x`; 0 for `x <= 0` | `pow`, `pow_max` |
   | `rotate_bits_left[k](x)`, `rotate_bits_right[k](x)` | `u` turned by `k` modulo `w` places; a negative `k` turns the other way | `rot`, `r_rotate_bits_left` |

   A result that is too large for the type wraps, as the `w` of `Int8(0)`
   never does, and as the top bit of `rotate_bits_left[1](Int8(…))` can.
4. **`k` is a parameter**, a constant: a variable is `valueAsType`
   (`rot_var`), none is `arityMismatch` (`rot_noparam`), and a string is
   `typeMismatch` (`rotstr`). For these two functions a float is
   `violatedConstraint` too (`rot_float`). `k` can be any expression that is
   known at compile time, a parameter of the function or a call included, and
   can have the keyword `shift` (`rotct`, `br_const` to `br_kw`, `br_call`).
   Two of them are `arityMismatch` (`rot2`), and a `Bool` or a type is
   `typeMismatch` (`br_boolv`, `br_ty`).
   - The others take in brackets only the type of `val`, by the keywords
     `dtype` and `width` (`br_clz_kwv`, `br_clz_kww`). An integer literal does
     not convert to it, `typeMismatch` (`paramkw`). Anything without a keyword
     is `arityMismatch` (`param`, `param2`, `br_clz_dt`, `br_vec`).
5. **The call** follows the settled rules: its argument is evaluated once and
   in turn (`order`, `nest`, `index`, `boom`), and its result needs no use
   (`stmt`, `stmt2`).

## Predictions

A predictor written from point 3 was right on 2,151 of 2,151 calls with
random numbers, in all 14 integer types, at `-O3` and at `-O0`.

## Not recorded

- `next_power_of_two(x)` where the power does not fit the type:
  `next_power_of_two(UInt8(129))` printed 200. The newest documentation says
  0, so this is undefined on the pin and fixed since.
- A function used as a value, `var f = count_leading_zeros`: `cannot use
  parametric function as a runtime closure`, with no class.
- `from bit import …` and a name that `std.bit` does not have, which have no
  class yet ([modules](../modules/README.md)).
