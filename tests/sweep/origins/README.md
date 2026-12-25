# Origins: the types of pointers, and what converts to what

A part of the feature *pointers and origins* (#1822), whose README is in
[pointers](../pointers/README.md). An *origin* names the values that a pointer
or a reference may point into, and is a part of its type:
`Pointer[Int, origin_of(x)]`.

## Rule

1. **The origin of a place** (`ty_*`, read from the message of
   `var z: Int = p`).

   | Place | Its origin |
   |---|---|
   | a variable `x`, or a `ref` to it, or `p[]` with `p` a pointer to it | `x` |
   | a field, an element of a tuple | `b.x.n`, `t[1]` |
   | an element of an array `xs` | `xs`, the array itself |
   | an element of a list, `xs.unsafe_ptr()` | `xs["element"]`: the elements, which are not `xs` |
   | `o.value()`, `d[k]`, `o[]` with `o` an `OwnedPointer` | `o["value"]`, `d["value"]` |
   | what an `Allocation` holds | `a["element"]` |
   | `o[]` with `o` an `ArcPointer` | `o` itself |
   | `x if c else y`, and pointers to them | both |
   | a leaked allocation | `MutUntrackedOrigin` |

   Indices are not told apart: `origin_of(xs[0])` is the origin of `xs[1]`
   too (`va_un_sub_list3`, `si_elem`). A repeated value counts once and the order
   does not matter; `origin_of(b, b.x)` keeps both (`un_dup`, `un_absorb`,
   `va_un_order`). `origin_of()` names nothing and is `ImmUntrackedOrigin`
   (`ad_origin_of_empty`).
2. **Can it change the target?** A pointer can when the place can be changed
   where the pointer is made. So it cannot for a `read` parameter or a `ref`
   parameter with no `mut`, nor when one part of a union cannot
   (`va_un_tern_mixmut`, `va_un_mixmut_ty`). What an `ArcPointer` holds can be
   changed even through a `read` parameter. `p.as_imm()`,
   `Pointer[mut=False, T, o]` and `ImmPointer[T, o]` cannot (`va_imm_*`).
   The origin of a `ref` parameter is of either kind: inside the function it
   counts as a third kind, neither changing nor reading.
3. **Conversion.** A pointer to a `T` with origin S converts without a call to
   a pointer to a `T` with origin D in exactly two cases:
   - both are of the same kind (changing, reading, or of the same `ref`
     parameter), and every value of S is *in* D; or
   - D only reads, and S and D name exactly the same values.

   So one step may widen the origin or give up changing, not both: with
   `var p: Pointer[mut=False, T, origin_of(t, u)]`, `p = Pointer(to=t)` fails
   and `Pointer(to=t).as_imm()` works (`un_mut_asread_loc2`).

   A value is in D when D names it, a struct it is a field of, or the array it
   is an element of. The elements of a list, the value of an `OwnedPointer`,
   an `Optional` or a `Dict` are **not** in their owner: `Pointer(to=xs[0])`
   does not convert to `Pointer[Int, origin_of(xs)]` (`va_un_sub_list`). A field of such an element is not in
   the origin of the elements: `Pointer(to=xs[0].n)` does not convert to `Pointer[Int, origin_of(xs[0])]`, and a
   function with the result `ref [self.xs[0]] Int` does not return `self.xs[0].n` (`wi_*`).
   An untracked origin names no values, so it is in every origin of its kind.
   Everything is in `MutUnsafeAnyOrigin` and `ImmUnsafeAnyOrigin` (rule 15), and a
   pointer with one of them converts to nothing else.
4. **Which error.** A pointer that does not convert is `typeMismatch` when D
   can change its target, or when neither S nor D names a value of the
   program (untracked, any, static). Otherwise the compiler says "invalid
   call to '\_\_init\_\_': lacking evidence to prove correctness", which is
   `unprovenConstraint`. As an argument, a pointer that does not fit its parameter is
   `typeMismatch` (`va_arg_wr_imm`, `si_param_o_mut_bad`).
   The same rule and errors hold for `var`, `return` and an assignment
   (`cv_var_*`, `cv_ret_*`, `cv_asg_*`).
5. **A given origin.** `Pointer[T, origin_of(a, b)](to=a)` and a `ref [a, b]`
   result may widen and give up changing at once (`un_mut_read_exp`,
   `si_two_noexp`, `un_ref_tern_ret`). A place that is not in the given origin
   is `noMatchingInit` for the first (`va_explicit_o_wrong`) and
   `escapingReference` for the second (`si_local_ref`, `si_elem_ref_asxs`).
6. **In a signature.**
   - `Pointer[Int]` with no origin is `arityMismatch`, in an annotation, a
     parameter and a field (`va_ann_noorigin`, `si_noparam`,
     `si_struct_noorigin`). `Pointer[Int, _]` and `Pointer` leave it open,
     for a variable or a parameter (`va_ann_unbound`, `si_bare`); a field
     must say it, so a struct that holds a pointer takes the origin as its own
     parameter: `var p: Pointer[Int, Self.o]` (`si_struct_*`).
   - With `Pointer[Int, _]`, or `[o: Origin]` and `Pointer[Int, o]`, the
     function takes every pointer and cannot change the target:
     `immutablePlace` (`si_ptr_w`, `si_param_o_w`). `Pointer[mut=True, Int, _]`,
     `MutPointer[Int, _]` and `[o: MutOrigin]` take only those that can.
     `[o: ImmOrigin]` takes both, and only reads (`si_param_o_*`,
     `si_mutptr`, `si_immptr*`).
   - The result may name the origin of an argument: `origin_of(a)`,
     `origin_of(self.n)`, `p.origin`, `o`. What the caller gets has the origin
     of what it passed, and can change it when that could
     (`si_ptr_ret*`, `si_self*`, `si_unbound_ptr`).
   - `ref [o] a: T, ref [o] b: T` needs two arguments of one origin; others
     are `typeMismatch` (`si_param_reuse*`, `si_ref_other*`). See rule 8.
   - `origin_of(a)` of a `read` parameter of type `Int` is
     `escapingReference`: it is passed as a value (`si_ptr_ret_int`). So is
     `origin_of(3)`. For a `var` parameter the caller gets a pointer to a value
     that is gone: `uninitializedUse` (`si_ptr_ret_var`).
   - An undefined name in `origin_of` is `unknownVariable`, and a variable in
     the place of an origin is `valueAsType` (`si_origin_*`).

7. **Parts in a signature.** `ref [self.x] T` and `ref [a[0]] T` give a
   reference into that part of the argument alone (`pa_r_*`, `pa_c_*`).
   - The body may return any place in one of the parts. Another place is
     `escapingReference`, and a part that the type does not have is an error of
     the declaration. All elements of a list count as one part, and they are not
     in the list, as in rule 3.
   - The caller may hold one part and change another. Two parts that overlap,
     one of them passed `mut`, are `argumentExclusivity` (`pa_x_*`, `pa_k_*`).
8. **Parameters with an origin.** What `[o: Origin](ref [o] a: T)` means
   depends on the bound of `o` (`op_one_*`, `oq_ch_*`):

   | Bound | The parameter `ref [o] a: T` |
   |---|---|
   | `Origin`, or `Origin[mut=m]` with `m: Bool` | is `ref a: T` |
   | `MutOrigin`, `Origin[mut=True]` | is `mut a: T`, but a place that cannot change is `typeMismatch` |
   | `ImmOrigin`, `Origin[mut=False]` | only reads, and gives a result that only reads |

   - The first argument with `o` says what `o` is: the place that is passed, or
     what the pointer that is passed points to. Every later one must be that
     place, a field in it, or a pointer to one of these; else it is
     `typeMismatch` (`op_two_*`, `oq_pt_*_two3`). Two that can change one place
     are `argumentExclusivity`.
   - `ref [a.x] b: T` takes only the part `x` of what is passed for `a`, and only
     when `a` is a `ref` parameter. With a `mut` or `read` one the call is
     `typeMismatch` (`op_twr_*`, `oq_pp_*`).
   - A result `ref [b] T` with `ref [a, c] b: T` keeps both `a` and `c` alive,
     whichever was passed (`oq_pp_7_ref`).
   - An origin parameter that no parameter of the function has is
     `arityMismatch` in a call (`op_unused`). A name that is not declared yet is
     `unknownVariable` (`op_later`, `op_undef`).
   - A value that no variable holds is read through the result (`op_ref_value`),
     and one with `MutOrigin` is `immutablePlace` (`op_mut_value`). Each function has origin
     parameters of its own (`op_same_name*`).
9. **Structs with an origin parameter**, `struct V[o: Origin]` with a field
   `Pointer[T, Self.o]` (`sh_*`, `sg_*`, `sc_*`).
   - The origins are part of the type. An initializer finds them from its
     arguments. `V[origin_of(a)]` writes them, by position or by name, and `V`,
     `V[_]` and `V[...]` leave them to the value (`sg_an_*`, `sg_tw_*`). Inside
     the struct the name is `Self.o`; `o` alone is `unknownVariable`
     (`sg_se_noself`).
   - A value converts to the type with more places in an origin, as in rule 2,
     but never gives up changing them. Else it is `typeMismatch`
     (`sh_fw_*_reassign`, `sg_es_*`), also between the elements of a literal
     and the values of a conditional expression (`sg_cp_pair`, `sg_cp_tern`).
   - `[o: MutOrigin]` takes only a place that can change; any other is
     `noMatchingInit` (`sh_in_mu_*`). With `[o: ImmOrigin]` the target cannot
     change through the struct (`sh_in_im_*`).
   - A method that returns `ref [Self.o] T` gives a place in the target, not in
     the struct (`sh_in_*_at`).
   - Every use of the struct is a use of its targets, and so is its destruction.
     So it is destroyed before what it points to (`sg_de_*`, `sg_dn_*`).
   - Two arguments that can change one place are `argumentExclusivity`, also
     when one of them is a struct that points to it (`sg_tw_same`, `sg_op_eq`,
     `sg_es_mut*`).

10. **Structs that hold a view**, with a field `Span[T, Self.o]` (`vi_*`, `vo_*`).
   - The field behaves as a pointer to the elements: rule 9 holds with the
     elements of the list as the target. So `a.append(1)` before a later use is
     `invalidatedReference` (`vi_*_outapp`, `vi_*_retpbad`). The type of the
     struct is written with that origin, `V[origin_of(a[0])]`; with
     `V[origin_of(a)]` it is `typeMismatch` (`vi_*_annel`, `vi_*_ann`). The
     target of a view of an array is the array.
   - A slice of the field has the field's origin. A method may return it or set
     the field to it (`vi_*_mrest`, `vi_*_mnxtset`).
   - When a struct that holds a pointer or a view has its last use in
     `v.p[]` or `v.s[i]`, it is destroyed right after the field is read, before the
     operands to its right are evaluated. The target lives on
     (`vo_dp_*`, `vo_dv_*`).
   - In `V(Span([T(1)]))` no variable holds the list. It lives as long as the
     struct is used, and can only be read through it (`vo_tm_*`).
11. **Structs that hold a view of a text**, `StringSpan[Self.o]` (`vt_*`, `vo_st*`).
   - Only `[o: ImmOrigin]` works. With `Origin` or `MutOrigin` no call of the
     initializer matches, and a function `f[o: Origin](s: StringSpan[o])` takes
     no argument (`vt_txo*`, `vt_txm*`, `vt_tg_*`).
   - The origin is the bytes of the `String`. Appending to it before a later use
     is `invalidatedReference`. A view of another text cannot be set
     (`unprovenConstraint`). A literal has the static origin.
12. **The variable of a loop has the origin of the whole list** (`lo_*`), as rule 2 of
    `pointers/` says of a pointer to it.
    - So an assignment to the variable of `for ref x in l`, `x = 5` or `x += 5`, and
      a call that takes `x` as `mut`, is a change of all of `l`. It invalidates every
      reference, pointer and view into `l` (`lo_int_*_forset`, `lo_int_*_formut`),
      but not `x`, nor a pointer to `x`, nor a reference to `l` itself. `l[0] = 5`, and `x = 5`
      after `ref x = l[0]` or in a loop over a view, do not.
    - A part of `x` has the origin of that part of `l`. So `x.a = 5` invalidates nothing
      (`lo_one_*_fld`), and with a list of lists `x[0] = 5` invalidates only what refers into
      the inner lists (`lo_lst_loop_elt_*`).
    - `for x in reversed(l)`, a loop over `f(l)` that returns `ref [l]`, and one over
      `h.xs` follow the same rule.
    - Every loop over an array that may change is a change of the whole array, even
      one that only reads (`lo_arr_loop_rd_ee`, `lo_a_*`). It invalidates a reference into a list
      in the array, but not one to an element. A loop over a `read` parameter does not.
    - `enumerate(l)` changes `l` in the same way, and so does `enumerate(reversed(l))`;
      `zip` does not, nor does `enumerate(Span(l))` (`lo_en*`, `lo_zip*`).
13. **`Span[T](x)`** is `Span(x)` with the type of the elements written, which converts
    the elements of a literal (`se_*`). `MutSpan[T](x)` needs an `x` that may change. Any misfit
    is `noMatchingInit`.
14. **Structs that take an origin beside a type or a value**, `struct V[T: Copyable, o: Origin]`
    and `struct W[n: Int, o: Origin]` (`mx_*`, `mn_*`, `mo_*`). Rules 9 to 11 hold for the origins, and
    the rules of `generic-structs/` for the others, in any order of the two.
    - An initializer finds every parameter from its arguments: `V(Pointer(to=a))` is
      `V[Int, origin_of(a)]` for an `Int` in `a` (`mx_p*_inf`). A list converts to the view that a
      parameter takes, `V([1, 2])` (`mo_ii_*`). Brackets in a call may give some of them, by position or
      name, `V[Int](p)`, `V[_, 2](p)`, `W[n=2](p)` (`mx_p*_one`, `mo_nm_*`).
    - In a type, brackets name every parameter that has no default value and that is not before `//`; else it is
      `arityMismatch` (`mo_na_c`). `_` leaves one to the value and `...` all the rest. The name alone, as the type of
      a parameter, leaves out all.
    - The result of a function names all, also those before `//`: `-> V[origin_of(x)]` with
      `T` before `//` is `invalidType` (`mx_pti_mk`, `mo_im_ti`).
    - An argument of another type or value is another type: `V[String, origin_of(a)]` takes no
      `V[Int, origin_of(a)]`, nor `W[2, _]` a `W[3, _]` (`mx_*_annwrong`, `mx_n*_parwrong`).
    - A function `f[T: Copyable](v: V[T, _])` finds `T` from `v` (`mx_*_gen`).
    - In `_ = V(Pointer(to=a), x)` the struct is destroyed before `a` (`mn_li_b`).

15. **A pointer to any origin** (`an_*`), `Pointer[T, MutUnsafeAnyOrigin]`. Each `p[]`, and
   each call that is given a value whose type names such an origin, is a use of
   every variable in scope that has a value there, declared before or after `p`
   (`an_inner`, `an_imm`, `an_st`). A variable that some path before it moved or left unset is not used: it dies as if
   there were no pointer (`an_mv_a`, `an_un`). `p == p`, `_ = p`, `var q = p`,
   `p.unsafe_offset(0)` and the declaration of `p` are no such uses
   (`an_eq`, `an_disc`, `an_cpd`, `an_b_off`). The compiler rejects a field with such a type.
16. **Origins through owners** (`ow_*`). `origin_of(o[])` of an `OwnedPointer` is a part
   of `o`. That of an `ArcPointer` is `origin_of(o)`, and a pointer to
   what it shares can change it even when `o` is only read (`ow_sig_r4`). In a signature they mean
   the same (`ow_sig_*`).
17. **An origin for `[o: MutOrigin]`** (`mb_*`) must be one that can change. One
   that only reads, and that of a `ref` parameter, are `typeMismatch` where the type is written (`mb_a`, `mb_f`,
   `mb_k`). Where the origin is found from the arguments, the call is `noMatchingInit` (`mb_b`, `mb_h`).
18. **What may be written as an origin** (`wr_*`). Where a type or a signature expects one, a type, a
   literal, a function or `None` is `typeMismatch`, a name that nothing has `unknownVariable`, and a
   variable that is no origin `valueAsType`. In `origin_of(…)` a type, a literal and a function are
   `escapingReference`. The error is the same in a signature, in the type of a variable and in a call.
19. **An index in an origin** (`ix_*`), `origin_of(xs[i])`. The index is not read, and the origin is that
   of every element, as for a number. It must have a type that an index may have (`noMatchingMethod`), its name
   must be known (`unknownVariable`), and so must its fields (`unknownAttribute`).
20. **Methods called on a struct with origins** (`st_*`, `sm_*`). In `V[origin_of(a)].make(p)` the
   origin is `Self.o` in the types of the parameters and of the result, so a pointer to `b` is
   `typeMismatch` (`st_makeb`, `st_ofb`), and `V[origin_of(a, b)].make(Pointer(to=a))` has the type
   `V[origin_of(a, b)]` (`st_makeab`). `V.make(p)` and `V[_].make(p)` find the origin from `p`.
   `V.two()`, whose parameters say nothing of it, is `arityMismatch`, inside `V` too (`st_two0`, `sm_own2`), but
   `Self.two()`, and `v.two()` on a value, give their own (`sm_self2`, `sm_val2`).
21. **A reference from a subscript that is looked up late** (`lg_*`). In `f(d[k], g(d))`, `d[k] += g(d)` and
   `print(d[k], g(d))` the lookup `d[k]` runs after `g`, when `d` is a dictionary or a struct with a setter (rule 4 of
   `../dict/README.md`). So what `g` changes ends no reference that `d[k]` gives. A struct with no setter runs
   its getter first, and then the same call is `invalidatedReference` (`lg_n_*`). So is `f(Pointer(to=d[k]), g(d))`.

## Not recorded

A program that reads an element after `l.append(…)` or `l = […]` in a loop over `l`
compiles, and reads freed memory.

| Program | The compiler's error |
|---|---|
| `Pointer[T, origin_of(T(1))]` | origin in origin specifier must outlive the expression naming it |

## Tested by prediction

A script applies rules 2 to 4 to every pair of a source and a target: 12
sources by 26 targets over structs of plain fields, and 40 sources by 34
targets over fields, lists, nested lists, arrays, `OwnedPointer` and
`ArcPointer`. The second set was run as a `var`, a `return` and an assignment.
The rule was corrected on the first set, and then gave the result and the
error of all 4,080 cases of the second. Its scripts are in the project files
under `pointers/`.

## Probes

- `ty_`: origins; `si_`: signatures; `un_`: unions and mixes.
- `pa_`: parts in a signature. `op_`, `oq_`: origin parameters. These are a
  sample of 757 programs that were run: where several programs with one form
  have the same result, two of them are kept.
- `sh_`: forms of a struct, `fw` with a fieldwise initializer and `in` with its
  own, by bound: `or` for `Origin`, `mu` for `MutOrigin`, `im` for `ImmOrigin`, `pm` for
  `Origin[mut=m]`. `sg_`: one program for each question. `sc_`: beside
  compile-time code and generic functions.
- `vi_`: forms of a struct with a view, by bound as for `sh_`, and the lifetime of
  the elements (`lt`). `vo_`: when the struct dies (`dp` with a pointer, `dv` with a
  view), temporaries (`tm`) and texts (`st`). `vt_`: views of a text, `txf` with a
  fieldwise initializer, `txo` with its own, `tg` in functions.
- `lo_`: loops, by the type of the list, the reference that stands before the loop, and what
  the loop does. `se_`: `Span[T](x)`.
- `mx_`, `mn_`, `mo_`: structs with an origin beside another parameter. The letters after
  `mx_p`, `mx_s` (a pointer or a view) and `mx_n` (a value) give the order: `to` is `[T, o]`,
  `ti` has `T` before `//`, and `mt`, `tu` and `tr` have `Origin[mut=m]`, `MutOrigin` and `ImmOrigin`.
- `cv_CONTEXT_ok_SOURCE`: every target that this source converts to, in one
  program. `cv_CONTEXT_no_SOURCE_to_TARGET`: a sample of the conversions that
  are `typeMismatch`. The contexts are `par` (the first set), `var`, `ret` and
  `asg`. In the names, `r` is a `read` parameter, `m` and `m2` are `mut`, `p`
  is `ref`, `um` and `ui` untracked, `am` and `ai` any, and `st` static.
