# Feature: function values that take or return references

A feature of the rule loop (#934)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
name of a function with a `ref` parameter, or of one whose result is a
reference, used as a value. Function values in general are in
[closures-types](../closures-types/README.md), and references that a function
returns are in [lifetimes](../lifetimes/README.md).

## Rule

### A function with a `ref` parameter (`rp_*`, `g*`)

Such a function has a hidden parameter in brackets, the origin of the
argument. So it behaves as any function with parameters whose brackets are not
filled in:

1. **It is no value of the running program.** Where no type is expected, as in
   `var h = f`, `[f]`, `(f, 1)`, `Optional(f)` or an argument for a type
   parameter, the use is `arityMismatch` (`rp_var*`, `rp_list`, `rp_tuple`,
   `rp_opt`, `rp_any*`). The same holds for a method with `ref self`
   (`rp_method`) and for a constant that names the function (`rp_ct_var`).
   A function that nothing calls is checked too (`rp_uncalled`), and the error
   takes its turn in the order of the text (`rp_order*`). So is a field, a
   result or a variable whose type is that of such functions, but a list or an
   `Optional` of them, which can only be empty, is fine (`rp_refty`,
   `gx_ann_*`).
2. **It converts to no function type.** Where a type is expected, the use is
   `typeMismatch`, whatever the type's convention for the parameter is: none,
   `mut` or `var` (`rp_imm`, `rp_mut`, `rp_varty`, `rp_arg`, `rp_ret`,
   `rp_kwarg`). Of several functions of one name the type still picks another
   one that fits (`rp_over*`).
3. **At compile time it is whole.** It can be a constant (`rp_ct*`,
   `rp_method_ct`, `gx_ct_*`), an argument in brackets for a parameter of the
   type `def(ref s: S) thin -> Int` or of a type parameter (`rp_bracket`,
   `rp_bracket_infer`, `gx_infer`), and an argument whose type is a type
   parameter bound by a function type (`rp_bound*`, `rp_method_bound`). A call
   of it then takes the origin from its argument.
4. **The conventions decide which types take it.** This is the same for a bound
   `F: def(ref s: S) -> Int` (`gb_*`) and for a type in brackets (`gk_*`). A
   type with `ref` takes functions whose parameter is `ref` or only read. A type
   with `mut`, `var` or no convention takes functions of the same convention or
   whose parameter is only read, never one with `ref`. The rule holds for each
   parameter alone (`gx_two1`). A function that raises fits none of these types
   (`gb_*_fra`). A method `S.m` follows the convention of its `self`
   (`g*_Sz*`), and a nested function that of its parameter (`gx_nested*`).
5. **Nothing else can be done with it.** `f == f`, `f + 1`, `not f` and `if f`
   are `missingMethod`, `print(f)` is `notPrintable`, `f.x` is
   `unknownAttribute`, `f[0]` is `arityMismatch`, `ref h = f` is
   `escapingReference` and `f = g` is `immutablePlace`. A statement that only
   names it, or `_ = f`, is fine (`rp_discard`, `rp_stmt`).

### A function whose result is a reference (`rr_*`)

1. **It is a value like any other.** `var h = g` holds it, and so do an array,
   a tuple, an `Optional`, a field and a constant. `h(s)` is then the same
   place that `g(s)` is: it can be read, stored to, changed in place, bound by
   `ref`, given to a `mut` parameter and returned as a reference (`rr_store`,
   `rr_aug`, `rr_ref*`, `rr_excl`, `rr_through*`, `rr_nested*`). It borrows its
   arguments as long as the reference is used (`rr_two_ref`, `rr_one_of_two`),
   and the rules on aliases compare the places (`rr_excl_same`).
2. **Its type names the places.** The type of `g` is
   `def(mut s: S) thin -> ref[s.n] Int`. The places are told by the position of
   the parameter and the part of it, so the parameter's name does not matter
   (`rr_ty_othername`), nor does the order of several places (`rr_two_ty_swap`),
   nor which element of a list or an array it is, whatever the index
   (`rr_ty_elem2`, `el_*`). A `ref` without places is
   an error (`rr_ty_empty`).
3. **It converts to a type with more places.** `ref[s.n]` converts to `ref[s]`,
   and `ref[a]` to `ref[a, b]`, never the other way (`rr_ty_wider`,
   `rr_two_from_one`, `rr_wide_to_narrow`, `rr_one_from_two`). An element of a
   list is no part of the list here (`rr_ty_elem_whole`, `el_list_whole`), but one
   of an array is a part of the array (`el_array_whole`). What a call then
   borrows is what the type says (`rr_wide_excl_ty`). The
   parameters that the function's reference points into must have equal conventions
   (`rr_imm_to_mut`, `rr_mut_to_imm`, `rc_*_ref_*`, `rc_*_wide_*`). Any other parameter
   follows the rule for all functions, so one that is only read stands for a `mut` one
   (`rc_other_mut`, `rc_m_wide`). A bound `F: def(s: S) -> ref[s] Int` and a type in
   brackets ask the same (`gr_*`). A type that also adds `raises` is chosen, and
   then the program is wrong, with `typeMismatch` (`rc_*_ref_1`, `rc_r_*`).
4. **It converts to a type whose result is the value.** `g` converts to
   `def(mut s: S) thin -> Int`, and each call copies what the reference names,
   also a value that is not copied implicitly (`rr_ty_plain`, `rr_param_plain`,
   `rr_plain_*`). No other type of the result is reached so (`rr_plain_conv`).
   Here `raises` may be added, and a parameter that is only read stands for a `mut` or a
   `var` one (`rc_*_val_*`, `gr_*_val`).
   A function that returns a value converts to no type with a reference
   (`rr_ty_from_plain`). Only the name of a function converts: a variable that
   holds one does not (`rr_plain_from_var`).
5. **Several of them take one type.** In a list literal and in `x if c else y`
   the wider type wins, and the value wins over the reference
   (`rr_wide_lit*`, `rr_plain_lit*`, `rr_plain_tern*`). Where neither converts to
   the other it is `typeMismatch` (`rr_lit_other`, `rr_tern_other`).

### A member of what a called value gives (`fm_*`)

`fs[0](3).x`, `h(2).y[1]` and `q.f(4).get()` are read as after a call of the
function by its name: the value is held until its member has been used, and then
dies (`fm_el_x`, `fm_fld`, `fm_tup`, `fm_nested`). It cannot be changed
(`fm_app`, `fm_asg`, `fm_aug`), and a member cannot be moved out of it
(`fm_move`).

## Rejections without a class

| Program | Message | Probes |
|---|---|---|
| a function type with a `ref` parameter as the type of a parameter, or inside it | parametric functions must not be used as arguments; pass as a parameter instead | `rp_refty_alone`, `rp_refty_param`, `gx_ann_nest`, `gx_ann_param_unused` |
| a constant whose type is written and does not take the function | cannot implicitly convert ... in comptime initializer | `gx_ct_type_mut` |
| a function with a `ref` parameter as a default value | cannot implicitly convert ... in default argument | `rp_default` |
| `ref` with no places in a function type | 'ref' result requires an origin specifier | `rr_ty_empty` |
| a place in a signature that ends before the call does | origin in origin specifier must outlive the expression naming it | `rr_esc` |
| a reference to a parameter of a type parameter's type | cannot return 'a's origin, because it might expand to a RegisterPassable type | `rr_generic` |

The bound `F: def(ref q: S) -> Int`, or `F: def(q: S) -> Int`, given a function that returns
`ref[q.n] Int` stops the compiler with an internal error, so no probe records it
([the record](../../../docs/conformance/compiler-bugs/issue-937-reference-result.json)
has the same error).

## Status

All steps of the loop are done. [behind.json](behind.json) lists nine of the 457
programs under #934: six `rr_*` programs, among them an overloaded function
(`rr_overl`), a method that returns a reference (`rr_method`, `rr_static`) and two
of the rejections without a class; a function with a parameter for its origin
(`rp_var_origin`); an empty `Optional` of functions with a `ref` parameter
(`gx_ann_opt`); and the moment when an argument dies that a reference result, read
as a value, came from (`gk_ref_fr`).
