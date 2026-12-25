# Feature: code generic over number types

The second part of the feature of #2052
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
functions and structs with a parameter `dt: DType`, that work on `Scalar[dt]`
and `SIMD[dt, n]`, and a `DType` as a value. How brackets are filled is in
[open-types](../open-types/README.md), what a vector does in
[simd](../simd/README.md).

In one sentence: a function generic over `dt` does for each type what the same
function written for that type does, and its body is checked once for a type
that is a number type but not known to be any one.

## Rule

### The body

1. **What runs is the function for that type.** `x + 100` wraps for `Int8` and
   not for `Int`; `/`, `//`, `%`, `**`, `min`, `abs`, `round` and the printed
   form are those of the type (`sc_double`, `sc_add`, `sc_div`, `sc_pow`,
   `sc_neg`, `sc_minmax`, `sc_abs`, `sc_max*`, `sc_MAX`, `sc_lt`, `sc_eq`,
   `sc_aug`, `sc_print`, `sc_string`, `bo_divmod`, `bo_divzero`,
   `bo_pow_neg`, `bo_floor`, `bo_rec`, `bo_ops_typed`, `bo_copy`, `bo_swap`,
   `bo_xor`, `bo_hash`, `bo_tstring`).
2. **A literal becomes a `Scalar[dt]`** where one is expected, and wraps
   (`sc_lit_int`, `sc_lit_300`, `bo_lit_big`, `bo_lit_expr`,
   `bo_lit_neg_unsigned`, `bo_eq_lit`, `bo_const*`, `bo_ctor_lit_big`,
   `bo_tern_lit*`, `sc_zero`). That holds for every number type without a
   parameter too: `var x: Int8 = 300` is 44 (`nl_wrap*`, `nl_neg_u`,
   `nl_add_big`, `nl_cmp_big`, `nl_bool`). A literal with a fraction is
   accepted in the body, and is an error for the types without fractions, as
   in point 4 (`sc_lit_float*`, `bo_cmp_flit`, `bo_flit_*`, `nl_float_*`).
3. **Nothing else converts by itself**: no `Int` variable, no `Int8`, no
   `Scalar[b]` of another parameter to `Scalar[dt]`, and no `Scalar[dt]` to an
   `Int` or `Int8`, even below `comptime if dt == DType.int8`
   (`bo_lit_var`, `bo_mix_int`, `bo_list_make2`, `bo_shift_int`,
   `sc_from_int_impl`, `sc_eq_mixed`, `bo_ret_int*`, `bo_call_int*`,
   `sc_dt_narrow`, `bo_vec_narrow`). One writes `Scalar[dt](n)`, `Int(x)`,
   `x.cast[b]()`, or `rebind[Int8](x)`, which is an error for another type
   (`sc_from_int`, `bo_mix_int_conv`, `sc_to_*`, `sc_cast*`, `sc_eq_cast`,
   `bo_bits`, `bo_ctor_self`, `sc_dt_rebind*`). `rebind` does the same for a vector,
   below a condition on its lanes too (`rb_*`). `x.cast[DType.int]()` is an
   `Int` (`dt_cast_*`). A `Bool` becomes a `Scalar[dt]` only for integer types
   and `DType.bool` (`sc_from_bool`, `bo_ctor_bool`, `nl_intable_bool*`).
   As an index, any integer type will do (`sc_index*`, `bo_index_*`).
4. **What only some types can do** is accepted in the body, and is a
   `violatedConstraint` when a call that runs or may run needs it for a type
   that cannot: `&`, `~` and shifts for floats, `-` for `Bool`, `<` for more
   than one lane, `range` over floats (`sc_and`, `sc_and_float`,
   `sc_and_uncalled`, `sc_shift`, `sc_neg_bool`, `bo_invert*`, `bo_range_*`,
   `sc_range`, `bo_vec_lt*`, `bo_ctor_two`, `nl_and_f`, `nl_neg_bool`).
   What no number type has is an error at once (`bo_ctor_str`, `bo_vec_kw`).
5. **`where dt.is_integral()`** moves that error to the call. Inside, the claim
   is known, and `comptime if` gives it too (`sc_and_where*`,
   `sc_shift_where`, `bo_where_*`, `bo_sqrt_*`, `bo_abs_float_only`,
   `bo_isnan`). Overloads may differ in it (`bo_overload_where`).
   `dt == DType.int8` and `or` work as claims, `dt in (…)` is never proved
   (`bo_where_eq*`, `bo_where_or`, `bo_where_in`), though `comptime if` takes
   it (`dt_ctif_*`). `comptime assert` is an error per type (`bo_assert*`).
6. A `Scalar[dt]` is an ordinary value: in lists, arrays, tuples, fields, for
   a type parameter `X`, as the type of a parameter, as a member of a trait
   (`sc_sum*`, `sc_array`, `sc_list_field`, `bo_list_*`, `bo_generic_*`,
   `bo_T_from_scalar`, `bo_param_scalar`, `bo_trait`, `bo_method*`,
   `bo_size`, `sc_bool`, `sc_if`, `bo_not`, `bo_and_or`).

Point 1 was tested with 120 random functions, each for three types against
the same function written for the type, and all agree; `random_*` are 25 of
them.

### The call

7. **`dt` is that of the first argument whose type names it.** `Int` is
   `Scalar[DType.int]` and `Float64` `Scalar[DType.float64]`, so a literal `7`
   gives `int` and `2.5` gives `float64`. Later arguments convert to it, a
   literal does and a variable does not: `f(Int8(100), 7)` works and
   `f(7, Int8(100))` does not (`sc_add*`, `sc_explicit*`,
   `ve_auto_two_lit*`). In `bo_param_scalar` the brackets give it.
8. **A `dt` that only the result names** must be written, `f[DType.int8]()` or
   `f[.int8]()`, or by name, `f[b=DType.int8](x)`; the place of the call
   does not give it (`sc_noinfer`, `sc_cast*`, `bo_method_ret`).
9. **An exact overload** wins: `f(x: Int8)` over `f(x: Scalar[dt])`, and that
   over `f(x: SIMD[dt, n])` for one lane (`bo_overload_*`).
10. **The number of lanes** is a `SIMDLength`. It is not inferred for a
    parameter `n: Int`, which has to be written (`ve_simd`, `ve_sum`,
    `ve_reduce*`, `ve_concat`, `ve_len_*`, `ve_splat*`). With it, a function
    works for vectors of all widths, one lane included, and a scalar goes to
    all lanes (`bo_vec_*`, `ve_scalar_to_vec`, `ve_alias`, `ve_struct`).
    `x: SIMD` has both, as `x.dtype` and `x.length` (`ve_auto*`, `ve_cast`).
11. **A struct** `V2[dt: DType]` works the same, infers `dt` from its fields,
    and prints as `V2[DType.float32](x=1.0)` (`sc_struct*`, `dt_mix_*`).
    `comptime F = Scalar[DType.float32]` is `Float32` (`bo_alias_*`).

### `DType` as a value

12. **It is a value like others**: in variables, fields, arguments, results,
    lists, tuples, `Optional`, keys, default values; it prints `int8`, `repr`
    gives `DType.int8`, and `.int8` is short for it where a `DType` is
    expected (`dt_print`, `dt_var`, `dt_copy`, `dt_field`, `dt_arg`,
    `dt_return`, `dt_list`, `dt_opt`, `dt_hash`, `dt_repr*`, `dt_short`,
    `dt_cmp_short`, `dt_default*`, `dt_in_tuple`, `dt_from_str2`).
    Its hash is that of a `UInt8` with a number of its own for each type, 135
    for `int8` (`dt_hash_codes`).
13. **It has** `==` and `!=`, but no `<`, no `DType()`, no conversion to `Int`
    or from a string (`dt_lt`, `dt_none`, `dt_int`, `dt_from_str`,
    `dt_unknown`). `is_signed`, `is_unsigned`, `is_integral`,
    `is_floating_point`, `is_numeric`, `is_half_float` and `is_float8` are as
    `dt_all` and `dt_all_f` list: `bool` is none of them, and a floating-point type
    of fewer than eight bits is not numeric. `dt_methods` and `dt_static` have the rest:
    - `size_of[dt]()` and `align_of[dt]()` are those of `Scalar[dt]`
      (`dg_size`, `dv_size*`).
    - `DType.exponent_width[dt]()`, `mantissa_width`, `max_exponent` and
      `exponent_bias` tell the parts of a floating-point type, and fail for any other
      (`ds_*`). The bias is `max_exponent - 1`, but `max_exponent` for a type
      with no negative zero, whose name ends in `uz`.
    - `DType._from_str(s)` takes `int8` and `DType.int8` alike, and gives an
      `Optional` (`ds_from_str*`).
    - `float8_e3m4`, `float6_e2m3fn` and `float6_e3m2fn` are members of which no
      number can be made (`dv_odd_*`).
14. **In brackets it must be known at compile time** (`dt_dynamic`). It may be
    computed there: by a function, `Scalar[wide(a)]`, by a condition, in a loop
    of `comptime for`, or be `x.dtype` (`dt_ct_fn`, `dt_fn_param`,
    `dt_expr_param`, `dt_loop_ct`, `dt_list_param`, `dt_ofvalue`,
    `dt_call_str`, `dt_const_table`, `dt_size`). It is a value and no type
    (`dt_value_param_type`).
15. **Types compare as their `DType`s do**: `Scalar[a] == Scalar[b]`,
    `Scalar[dt] == Int` (`dt_struct_eq`, `dt_type_is`, `dt_eq_param`,
    `sc_dt_eq`, `bo_ctif_*`, `dt_match`).
16. **More values than lanes.** `Int8(3, 4)` is `3`, and `SIMD[DType.int8, 2](1, 2, 3)`
    is `[1, 2]`: the first values fill the lanes, and the others are only
    evaluated (`nv_*`, `bo_ctor_two`). Each must fit the element type as a
    single one of several does, so an `Int16` or a `Bool` beside an `Int8` is
    `noMatchingInit`, and so are two variables of `Int8` for `Int`, and any two
    values for `Bool`.

## What the model does not do

The probes that disagree with the model, in [behind.json](behind.json), need:

- a number of lanes that is half or twice an unknown one (`ve_auto_dtype`,
  `ve_len_other`), or a value (`ve_reduce_doc`);
- a literal as an operand of an operator of the program's own struct
  (`dt_mix_dunder`).

## Probes

`sc_*`: one scalar parameter; `bo_*`: bodies; `ve_*`: vectors; `dt_*`: `DType`
as a value, `ds_*`, `dv_*`, `dg_*`: its members and what it is asked; `nl_*`: literals of number types without a parameter.
