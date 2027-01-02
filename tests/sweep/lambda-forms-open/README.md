# Feature: arguments whose type is left open

A part of [lambda-forms](../lambda-forms/README.md) (#2504): `Some[Writable]`, `List[_]`,
`SIMD` and the like as the type of an argument, in a function type and in a `lambda`.
In a function they are the rule of [comptime-params](../comptime-params/README.md).

## Rule E

This rule explains the recorded result of every probe in this folder.

1. **An open type is a parameter with no name.** `x: Some[K]` stands for `T: K` in
   the brackets and `x: T`. `List[_]` stands for `T: B` and `x: List[T]`, where `B` is the
   bound that the struct writes for that parameter, `AnyType` for `List` and
   `Optional` (`fp_list_*`, `fp_optional_*`, `fp_own_bound*`). A struct written with no
   brackets leaves all its parameters open, and with `[_]` those that have a default keep it
   (`fp_simd_all_open`, `fp_own_default_*`). A pointer's `_` is its origin
   (`fp_origin_*`, `fp_span_open`, `fp_mut_pointer*`).
   They come after the parameters that are written, in the order of the arguments
   (`fp_order_*`, `fp_two_hidden_*`).
2. **A function type may have them**: `def(Some[Writable]) -> None`. By point 1 it is a type
   with brackets, and all of [rules C and D](../lambda-forms-types/README.md) hold for it. A
   `thin` one may only be the type of a parameter in brackets (`fp_some_thin_*`), it may have a
   name (`fp_named`), and each call through it may use another type (`fp_some_twice`).
3. **What fits** is decided after point 1, on both sides. So `k[T: Writable](x: T)` fits
   `def(Some[Writable])`, and `k(x: Some[Writable])` fits `def[T: Writable](T)`
   (`fp_some_given_generic`, `fp_generic_given_some`, `fp_closure_*`,
   `fp_pass_on_*`). The number, order, kinds and bounds must be the same:
   `def[T: Copyable](List[T])` and `x: List[_]` differ (`fp_list_*_misfit`,
   `lg_auto_param_fits`, `fp_two_hidden_same`, `fp_some_and_traits`). It does not fit a
   type with no parameter, `def(Int)`, nor the reverse (`fp_some_for_plain_type`,
   `fp_some_plain_function`).
   - In the methods of a trait the two forms differ: `traitConformance`
     (`fp_trait_impl_brackets_for_some`).
   - `ref Int` is not such a parameter: `def(ref Int)` takes `k(ref n: Int)`, and
     `def[o: Origin](ref[o] Int)` does not, nor the reverse (`fp_ref_origin_*`).
   - An origin in brackets is a written parameter, and the `_` of a pointer is a hidden one. So
     `k[o: Origin](p: Pointer[Int, o])` fits `def(Pointer[Int, _])`, and with two pointers only when
     `o` is that of the first one (`og_named_then_hidden`, `og_hidden_then_named`). `Origin` stands for two
     parameters, whether the pointer may change its target and the origin. Those of `[o: Origin, u: Origin]` are
     in another order than those of two `_`, and do not fit them (`og_two_named`), unless they stand before `//`
     (`og_two_named_inferred`). A value in brackets counts in the same order (`og_*value*`).
   - `k[3]` of `k[n: Int](x: Some[K])` leaves the open one, and fits
     `def(Some[K])` (`fp_partial_hidden*`). It fits no `var` (`fp_hidden_bound_in_var`).
4. **They cannot be given in brackets by a call**: `arityMismatch` when the type has only open
   ones (`fp_bracket_given`). With `def[T: Writable](T)` as the type they can, whatever the
   function wrote (`fp_type_brackets_given`).
5. **A `lambda`** may have such arguments, with or without brackets, in a `var` or a constant, and
   is then as generic as with brackets (`lg_auto_param_*`, `lg_direct_open`,
   `lg_open_*`).
   - With no types it takes them from the function type, as any other (`lg_some_type_lambda`,
     `fp_lambda_*`, `fp_default_lambda`).
   - Only here the form counts: a `lambda` where it is given must have as many parameters in
     its brackets as the type writes. `lambda [T: Writable](x: T)` does not fit
     `def(Some[Writable])`, and `lambda (x: Some[Writable])` not
     `def[T: Writable](T)` (`fp_lambda_brackets_for_some`,
     `fp_lambda_untyped_brackets_for_some`, and `lg_some_pass` in
     [lambda-forms](../lambda-forms/README.md)). Held in a variable, it
     fits by point 3 (`fp_lambda_var_some_for_brackets`).

## Errors

The classes are those of the other folders. `def(Int) -> List[_]` is `invalidType`, since a
result cannot be open (`fp_result_open_error`).

## Probes

`fp_*` function types, `lg_*` `lambda`s. `fp_rand_*` are random pairs of a function type and a
function with written and open parameters. Whether each pair fits, and what the call prints, was
predicted by points 1 and 3 before it ran: 40 of 40 programs agree, and 16 are recorded.

## Status

The model follows the rule. `behind.json` lists what it still gets wrong:

- An origin that is not the only written parameter, or not the first: `og_two_named_both`, `og_two_named_inferred`,
  `og_named_type_hidden_fun`, `og_*value*`. The model reads an origin in brackets as `_`, and marks a function type
  where the two differ as outside the subset.
- `fp_ref_origin_*`: for the same reason `ref` and `ref[o]` are one type to the model.
- `og_span_named`: a view never gives its origin to a parameter `o: Origin`, as in a call
  ([origins](../origins/README.md)).
- `fp_comptime_name_params`, `og_constant_with_value`: a constant with parameters whose value is a function type.

All wait under #2501.
