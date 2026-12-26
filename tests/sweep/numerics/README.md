# Feature: limits and special values of numbers

A part of the feature *names of the library* (#2079) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)); see
[library-names](../library-names/README.md). The functions here are in
`std.utils.numerics` and must be imported (`nu_noimp`).

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`isnan(x)`, `isinf(x)`, `isfinite(x)`** are the functions of the same
   names of `std.math` ([math](../math/README.md), point 7): one `Bool` for
   each lane (`nu_isnan`, `nu_isnan_math`, `nu_isnan_inf`, `nu_overflow`,
   `nu_simd`). An integer is always finite (`nu_int`, `nu_int2`, `nu_int3`,
   `nu_isinf_int`). A text or a `Bool` is `typeMismatch` (`nu_isnan_str`,
   `nu_isnan_bool`).
2. **`max_finite[dt]()`, `min_finite[dt]()`** are the greatest and the least
   finite value of the numbers with the `DType` `dt`, as a value of that type:
   for floats the greatest and its negative, for integers the ends of the
   range, for `DType.bool` `True` and `False` (`nu_max`, `nu_max_int`,
   `nu_max_int2`, `nu_max_int3`, `nu_max_small`, `nu_max_bool`,
   `nu_max_type`).
   - `dt` is a constant (`nu_max_var`), written with its dot alone if one likes
     (`nu_max_dot`), or a parameter (`nu_max_generic`, `nu_max_param`, `nu_inf_param`,
     `nu_inf_param_int`). It is a `DType` and no
     type (`nu_max_typearg`), and must be given (`nu_max_noparam`).
3. **`max_or_inf[dt]()`, `min_or_neg_inf[dt]()`** are the infinities for
   floats and the ends of the range for integers (`nu_maxinf`,
   `nu_maxinf_uint`).
4. **`inf[dt]()`, `neg_inf[dt]()`, `nan[dt]()`** are the special values of a
   float type (`nu_inf_types`, `nu_inf_int_conv`), and `violatedConstraint`
   for another (`nu_inf_int`, `nu_nan_int`). They calculate as IEEE 754 says;
   `max` and `min` of a NaN and a number give the number (`nu_inf_arith`).
   `Float64.max` is the infinity, `Float64.max_finite` is not
   (`nu_inf_members`).
5. **`nextafter(x, y)`** is the next `Float32` or `Float64` after `x` on the
   way to `y`: `y` if they are equal, the least positive number after 0, the
   greatest finite one before an infinity, and a NaN if either is one
   (`nu_next`, `nu_next2`, `nu_next_inf`, `nu_next_zero`), and so in each lane
   (`nu_next_lanes`). Both have one type (`nu_next_mixed`,
   `nu_next_mixed2`), and another float type is `violatedConstraint`
   (`nu_next_f16`).
6. **`get_accum_type[dt]()`** is `float32` for `float16` and `bfloat16`, and
   `dt` for the others tried; with `preferred_accum_type=DType.float16`,
   `float16` stays (`nu_accum`).
7. **`FPUtils[dt]`** has the parts of a float as static methods: the number of
   bits of the fraction and of the exponent, the bias, and for a value its
   exponent, fraction and sign as they are stored (`nu_fpu`, `nu_fpu2`), and
   the masks of the parts (`nu_fpu_masks`). All are `Int`s. The bits of a value are
   read as a signed integer of their width, and `get_exponent` keeps the bits
   above them: it is -384 for `Float32(-2.5)`, where `get_exponent_biased` is
   128 (`nu_fpu_values`). Another type is `violatedConstraint` (`nu_fpu_int`).
