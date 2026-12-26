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
5. **A view or a pointer can hide the same parameter** (`vo_*`, `vt_*`). A parameter
   `s: Span[T, _]` or `p: Pointer[T, _]` leaves open whether what it is given may
   change, so all of these rules hold for its function too. It is the same where a
   list, an `Optional`, a tuple or a struct with an origin holds the view. A type
   that says it leaves nothing open: a function with an `ImmSpan[T, _]`,
   `MutSpan[T, _]`, `ImmPointer[T, _]`, `StringSpan`, a view whose origin is an
   `ImmOrigin` in brackets, or a `Span[T, ImmStaticOrigin]`, is a value like any
   other, whose type is written with the same parameter (`sm_span_*`).
6. **Nothing else can be done with it.** `f == f`, `f + 1`, `not f` and `if f`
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
   nor which element of a list it is (`rr_ty_elem2`). A `ref` without places is
   an error (`rr_ty_empty`).
3. **It converts to a type with more places.** `ref[s.n]` converts to `ref[s]`,
   and `ref[a]` to `ref[a, b]`, never the other way (`rr_ty_wider`,
   `rr_two_from_one`, `rr_wide_to_narrow`, `rr_one_from_two`). An element of a
   list is no part of the list here (`rr_ty_elem_whole`). What a call then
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

### Which names are such values (`val_*`, `gs_*`, `gt_*`, `fe_*`, `rx_*`, `lo_*`)

1. **A method**, `S.m`, whose first parameter is then the receiver (`rr_method`, `rr_static`).
2. **One of several functions of a name.** The expected type chooses it, also among functions
   with `*xs` or with a reference as the result, and a later call of the value does not choose
   again (`val_ov_*`, `gs_*`). Just one of them must convert to it (`gt_*`): none is `typeMismatch`, and two are an
   error even if one has the very type, such as `a: Int` and `var a: Int` for `def(var a: Int)`. In `x if c else y` each arm is chosen by itself. Where no type
   is expected, an arm with one declaration gives the type for the other (`val_cd_*`).
3. **A function with an origin in brackets**, `def f[o: ImmOrigin](ref[o] s: S)`. Its value has a
   type that no program can write. It says which parameters share an origin, and converts to no written
   type (`val_or_*`, `val_oq_*`, `val_os_*`, `val_oz_*`).
4. **An element of a list, an `Optional`, a dictionary or a tuple** (`fe_*`, `val_op_*`). A `for` over a
   list of functions gives values that are called as any other (`lo_*`).

A function that returns a reference may be given for a type parameter or a parameter in brackets whose
type returns the value. The call then copies the value before its argument dies
(`val_pr_*`, `val_ps_*`).

### Several methods of a name (`sm_*`)

`o.f`, named with no call where the struct has several methods `f`, is what the
name of several functions is, none of which is chosen. Where a type is expected
it is `typeMismatch`, whatever the type, and elsewhere `ambiguousCall`.

### A value given to a type parameter (`oa_*`, `ob_*`, `og_*`, `ga_*`)

A function bound by `F: def(var S) -> None` takes its argument where the caller made it, without the move
that a call by the function's name makes (`oa_*`, `ob_*`). When both the function called and its
argument have several declarations, each pair is tried, and a pair fits when exactly one
declaration of the argument converts (`og_*`). Where one declaration of the function called takes the
argument by a type parameter, or by a type that holds one, and fits the arguments before it, the call is
`ambiguousCall`, whatever the others take (`og_i`, `og_k` to `og_o`).

`map`, `filter`, `take_while` and `drop_while` take only functions that read their parameter, and `map`
also one that owns it. Any other is `noMatchingInit` (`map_*`, `filter_*`, `take_while_*`, `drop_while_*`).

### A member of what a called value gives (`fm_*`)

`fs[0](3).x`, `h(2).y[1]` and `q.f(4).get()` are read as after a call of the
function by its name: the value is held until its member has been used, and then
dies (`fm_el_x`, `fm_fld`, `fm_tup`, `fm_nested`). It cannot be changed
(`fm_app`, `fm_asg`, `fm_aug`), and a member cannot be moved out of it
(`fm_move`).

## Rejections without a class

| Program | Message | Probes |
|---|---|---|
| a function type with a `ref` parameter, an open view (`vo_arg_*`, `vo_unu_*`) or brackets (`ow_param_type`) as the type of a parameter, or inside it | parametric functions must not be used as arguments; pass as a parameter instead | `rp_refty_alone`, `rp_refty_param`, `gx_ann_nest`, `gx_ann_param_unused` |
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

All steps of the loop are done, and the model follows the rule. [behind.json](behind.json) lists
the probes on which it disagrees, each under the issue that it waits for:

- two arguments of one origin that the type of a function names (`val_oz_*`), the origin of a
  text in a type (`val_or_n`), a pointer parameter in the type of a bracket parameter
  (`vo_brk_p`), `ImmOpaquePointer[_]` (`vt_*_opq`), a struct with an origin given to a function that a
  variable holds (`vt_own4`), and the origin of a list, `s.origin` (`vt_res1`), under #1822;
- `f if True else g` in a constant, for functions with a hidden parameter (`vo_cti_*`), and types of functions
  with brackets of their own, `def[w: Int](i: Int) -> None` (`ow_*`), under #1814. Such a function is
  no value of the running program, as one with a `ref` parameter, but a constant, a bound and a parameter
  in brackets take it;
- a list of views as the type of a parameter (`vt_*_listspan`), under #1822;
- the class of an error (`ga_*`, `val_cd_g`), under #1596: a generic function where a
  function type is expected is `typeMismatch`; and several methods as the right operand of a
  number literal or in a pack (`sm_operand`, `sm_pack`);
- two of the rejections without a class, which the model reads as syntax errors (`rr_esc`,
  `rr_ty_empty`), under #1600;
- the call of what an empty `Optional` of such functions holds (`val_op_d`), under #1596.

A function with `*a: Int` given to and returned by a generic function is, when called, a use
of an uninitialized value to the compiler, so no probe records it.
