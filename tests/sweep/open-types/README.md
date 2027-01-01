# Feature: types with open parameters

The first part of the feature of #2052
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
`P[3, _]`, `P[...]`, a bare `P` and a constant with parameters of its own mean,
and where each may stand. The second part is
[number-generic](../number-generic/README.md). The parameters themselves are
in [comptime-params](../comptime-params/README.md) and
[generic-structs](../generic-structs/README.md).

In one sentence: brackets may leave parameters open, what is open is filled
later, by more brackets, by an argument or by a value, and only a place that
has something to fill it from accepts an open type.

The probes use `P[a: Int, b: Int]`, `D[a: Int, b: Int = 7]`,
`Z[a: Int, b: Int = a + 1]`, `B[X]` with a field of the type `X`, and
`V[X, n: Int]`.

## Rule

### What the brackets bind

1. **Arguments by position** go to the parameters that are still open, in the
   order of their declaration, but for those before `//` and those after `*`.
   **Arguments by name** go to theirs, in any order (`al_under_first`,
   `al_kw_bind*`, `al_under_kw_order`, `ar_kw`, `io_arg_and_pos*`,
   `ar_kwonly_param_under`).
2. **`_`** in the place of an argument leaves that parameter open, `name=_` too
   (`al_under*`, `al_both_under`, `al_kw_under*`, `ar_kwonly_param_kwunder`).
   **`...`** leaves open all that nothing else binds, those before `//` and
   after `*` included. Only arguments by name may follow it (`al_dots*`,
   `al_swapdots`, `ar_kwonly_param_dots`, `ar_kw_dots`, `ar_def_dots_kw*`).
3. **A parameter that the brackets do not mention** takes its default value,
   which may depend on others, open ones included: `Z[_]` is a type with one
   open parameter, whose `b` is `a + 1` (`al_default`, `al_dep_default*`,
   `ar_dep_default*`). One before `//` stays to be inferred
   (`ar_inferonly_struct*`). Any other is an error, even where the type is not
   used: "failed to infer parameter 'b', specify the parameter or use '_' or
   '...'", an `arityMismatch` (`al_missing*`, `ar_missing`, `va_missing`,
   `fd_missing`, `al_dict_missing`, `al_simd_missing`).
4. **A bare name** is the name with `[...]`, where all is open, the defaults
   included; `[]` binds every default (`al_bare`, `al_default_bare*`,
   `al_default_alldots`, `un_empty*`).
5. **Errors of the brackets.** Too many arguments, or brackets on a type with
   nothing open, are an `arityMismatch` (`al_three`, `al_too_many`,
   `al_plain_*`, `ar_plain_struct_under`, `al_default_over`). A name that is
   not there, is bound already or stands twice is an `unexpectedKeyword`
   (`al_kw_unknown*`, `al_kw_bound`, `al_under_dup`, `al_arg_dup_kw`). A value
   of another type is a `typeMismatch` (`al_wrong_type*`, `ar_err_value_type`,
   `pa_wrong_arg`), an unknown name an `unknownVariable`
   (`al_bad_unused_deep`, `ar_err_unknown*`). An error of the brackets comes
   before one of the value (`va_err_brackets`).
6. **A variadic parameter** `*ns` is opened by `...` or by the bare name. `_`
   and `*_` are errors there (`ar_star_params*`, `va_tuple_*`).

### An open type with a name

7. `comptime Q = P[3, _]` names an open type, at the top, in a function or in a
   struct (`al_local*`, `al_member`, `al_member_in`, `al_param`). `Q[4]` fills
   what is open, by position or name, again in part if wanted (`al_twice*`),
   and is the same type as `P[3, 4]` (`al_same*`, `al_diff`, `al_eq_types`,
   `al_print*`). A default that is still open counts when nothing fills it:
   with `Q = D[3, _]`, `Q(1)` is a `D[3, 7]` (`al_default_under*`,
   `al_default_dots*`).
8. **`Q.a` is known when `a` is bound.** Otherwise it "refers to an unbound
   parameter", an `arityMismatch`, as any member that needs it does; a member
   that needs none can be read (`al_param_read*`, `al_member_free`,
   `al_member_open*`, `al_member_default`, `ar_unbound_in_body`).
9. **A constant with parameters**, `comptime Q[k: Int] = P[k, k]`, is such a
   name whose parameters are its own. It may be a type or a value, and takes
   defaults, `*`, `//`, `*ns`, `where` and `_` like a function (`pa_default*`,
   `pa_kw*`, `pa_inferonly`, `pa_star`, `pa_where`, `pa_partial`,
   `pa_too_many`, `pa_missing`). Its value may be open itself:
   `Q[1][2]` (`pa_partial_under*`). It may use names around it and those
   declared later (`pa_local_param`, `pa_member*`, `pa_undecl_later`), is
   checked when nothing uses it (`pa_unused_*`, `pa_ann_bad`), is not
   overloaded (`pa_overload`), and may not name itself (`pa_rec`).
   A use of it equals its value, for unknown arguments too (`pa_same*`).
   Where a type is expected the bare name has its parameters inferred
   (`pa_default_all_bare`, `pa_infer`); as a value it needs brackets
   (`pa_default_val*`).
10. **Functions** follow the same rule: `comptime g = f[3, _]` and then
    `g[4]()` (`al_fn_*`). In a call, what is open is inferred from the
    arguments, before any default value (`al_fn_call_under*`,
    `al_fn_infer_over_default`, `al_fn_default_under`).

### Where an open type may stand

11. **The type of an argument.** Each open parameter becomes a parameter of the
    function, inferred from the argument (`ar_bare`, `ar_under`, `ar_dots`,
    `ar_part*`, `ar_alias*`). So:
    - Its value is read as `x.a`: in the body, in the types of later
      arguments, in the result, in `where` and in `comptime if`
      (`ar_result*`, `ar_two_link*`, `ar_param_const`, `ar_where*`,
      `ar_ctif`, `ar_typeparam_read`, `ar_name_*`).
    - The body is checked once, with values that are not known: a function that
      wants `P[_, 4]` does not take a `P` (`ar_uncalled_err`,
      `ar_calls_open*`, `ar_ann_local*`, `ar_typeparam_print`).
    - Two arguments have parameters of their own (`ar_two`, `ar_two_open_eq`),
      unless the second is `type_of(x)` (`ar_two_same*`).
    - Brackets of a call do not reach them (`ar_explicit*`).
    - An argument of another type converts when that determines all that is
      open: `3` to an `Optional`, or to a `Scalar` (`ar_opt_lit`, `ar_scalar`,
      `ar_simd_int*`, `ar_scalar_list`, `ar_open_convert*`, `ar_list_bare`).
    - It holds for every kind of function and argument: methods, `__init__`,
      operators, nested functions, `mut`, `var`, `ref`, `*xs`, by name
      (`ar_method`, `ar_static`, `ar_init`, `ar_op`, `ar_closure`, `ar_mut`,
      `ar_var*`, `ar_ref*`, `ar_variadic`, `ar_kwarg`). A method of a trait may
      write it in one form and the struct in another (`ar_trait_impl*`).
      `self` may not have such a type (`ar_self_typed*`), and in a struct `S`
      the bare `S` is not `Self` (`ar_self_*`).
    - A bare name binds no default, `D[3]` and `D[_]` do (`ar_default_*`,
      `ar_defer_default_use`).
12. **Among overloads**, the exact type wins over a partly open one, and that
    over a bare one (`ar_overload`, `ar_overload_part`). Two that both leave
    one open are ambiguous where both fit (`ar_ov_part_two*`). `f[X](x: X)`
    has one parameter and so wins over `f(x: P)` with its two
    (`ar_ov_open_vs_gen`). `f(x: P)`, `f(x: P[_, _])` and
    `f[k: Int, j: Int](x: P[k, j])` are the same signature, a `duplicate`
    (`ar_overload_same`, `ar_overload_gen`). A function that takes the argument
    as it is wins over one that makes an `Optional` of it (`co_ov_set_optional`,
    `co_ov_optional_convert`).
13. **Inside another type** of an argument: `List[P[3, _]]`,
    `Optional[P[_, 4]]`, `Tuple[Int, P[_, 4]]`. There a bare name is not open:
    `List[P]` is a `typeMismatch` (`ar_nested_*`, `ar_list_nested*`,
    `ar_list_elem_*`, `ar_opt_nested_bare`, `ar_tuple`, `ar_own_nested_bare`).
    `var a = [P[3, 4](1)]` is an `Array`, so it fits no `List[P[3, _]]`
    (`ar_nested_under*`).
    **`*ns` and `*Ts`.** A struct `S[*ns: Int]` is open as `S` and `S[...]`, and
    `x.ns` holds what the argument gives, in any number (`sv_bare_first`,
    `sv_dots`, `sv_empty`, `sv_loop`, `sv_two`, `sv_types`), also after other
    parameters (`sv_mixed*`). `def f[*ns: Int](x: S[*ns])` infers all of them and
    `x: S[a, 2]` one by one (`sv_named*`, `sv_ns`, `sv_types_named`).
    `Tuple[*Ts]` is a tuple of the types `*Ts`, and `Tuple` or `Tuple[...]` that of
    any types, `x.Ts` (`tp_brackets*`, `tp_empty`, `tp_x_ts`, `tp_two`, `tp_not`).
    `x[i]` has the type `Ts[i]`, of which only the bound is known, `Movable` for
    a bare `Tuple` (`tp_index*`, `tp_loop`, `tp_print*`, `tp_copy`). `*Ts` must be all
    of the tuple, `badUnpack` otherwise, and `Tuple[Int, _]` is `arityMismatch`
    (`tp_mixed`, `sv_tuple_two`). `len(x)` is no value of compile time, `len(Ts)`
    is (`sv_tuple_T`, `tp_ts_len`). A tuple dies only if all its types are known
    to, so a struct with a field `Tuple[*Ts]` needs `Ts: Deinitable`
    (`tp_struct*`).
14. **The type of a parameter**: `f[v: P[3, _]]()` (`pp_*`).
15. **The type of a variable that has a first value** (`va_*`, `al_var_ann*`).
    The value gives what is open, by its type or by a conversion that
    determines it: `var x: Optional = 3`, `var x: SIMD[_, 4] = [1, 2, 3, 4]`
    (`va_conv*`, `va_open_convert*`, `va_array_lit*`, `va_num_*`, `va_list_*`,
    `va_opt*`). Afterwards the variable has that one type (`va_then_assign`).
    `ref y: P = x` too (`va_ref_open`).
    - A default value that names an open parameter is not compared with the
      value: `var x: Z[_] = Z[3, 9](1)` gives `x` the type `Z[3, 9]`, although
      `b` is `a + 1` by default. Any other default is, `D[_]` for a `D[3, 9]`,
      and the type of an argument compares both (`va_dep_default*`,
      `va_default_not_dep`, `ar_dep_default_bad`).
16. **A call** infers what is open: `V[_, 2](3)`, `P[3, _]` never, since no
    argument tells `b` (`va_call_*`, `al_infer*`, `pa_infer`). What stays open
    is a `noMatchingInit`, also where the place of the call has a full type, as in
    `var d: Dict[Int, Int] = Dict()` (`bc_*`). A static method of a bare name works alike, but for
    the class, `arityMismatch` (`al_static*`).
17. **Nowhere else.** A field, a result, the type of a constant and a variable
    without a value need a type with nothing open, an `invalidType` otherwise
    (`fd_*`, `ar_result_bare`, `ar_result_under`, `al_result_type_open`,
    `al_field_type_open`, `al_ct_typed_*`, `va_noinit`). As the argument of a
    type parameter, `List[P[3, _]]` for a variable or `f[Q]()`, it is a
    `typeMismatch` (`al_as_type_param*`, `va_type_arg*`, `va_list_part`). A
    function with an open argument is not a value (`ar_fnvalue`).

### Parameters before `//`

18. They are inferred, from the arguments or from the types of the values of
    the other parameters: `f[Float64(2.2)]()` for
    `f[dt: DType, //, v: Scalar[dt]]()` (`io_*`). Only a name gives one
    directly (`io_kw*`, `io_uninferred*`). Without `//` nothing is inferred
    from another value (`io_not_only*`). `//` stands once, and not first
    (`io_first`, `io_two_slashes`).

### Generic types of the library

19. **They follow the rule as structs do** (`co_*`): `List`, `Optional`, `Array`,
    `Dict`, `Set`, `StaticTuple`, `IndexList`, `BitSet`, `Counter`, `Deque`,
    `LinkedList` and `BinaryHeap`. Their parameters have names, which brackets and
    members use: `Array[T=Int, length=2]`, `x.ElementType` for a `Deque`, `x.V`
    for a `Counter` (`co_ar_kw_*`, `co_*_member*`). The name of the one of `List`
    is only for members (`co_ov_list_kw`).
20. **`Dict`, `Set`, `Counter` and `IndexList` have a parameter more**, with a
    default value. A bare `Set` leaves it open and `Set[_]` does not, so both
    may be declared, and `Set[_]` wins (`co_tw_*`, `co_ov_set_*`,
    `co_ov_dict_dots`).
21. **Literals** convert to an open type of their kind: that of a list to a
    `List`, an `Array`, a `Deque` or a `LinkedList`, that of a dictionary to a
    `Dict`, and `{1}` to a `Set`, a `Counter`, a `Deque` or a `LinkedList`
    (`co_ov_literal_*`, `co_*_set_literal`, `co_se_list_literal`).
    None converts to an `Optional` of its own type: `noMatchingInit` (`ob_*`,
    `co_op_dict_literal`). There braces hold the arguments of the initializer:
    `{}` is `None`, `{3}` holds `3`, and `{1, 2}` fits none (`ob_e_*`, `ob_s_*`).
    Where the `Optional` leaves open what it holds, the value in the braces says it (`oc_*`).
    A dictionary literal for any other `Optional[T]` is `typeMismatch` as an
    argument. A comprehension converts.
22. **The body knows only the bounds** of the library's own parameter. They are
    weak: with `d: Deque`, a value of the type `d.ElementType` has no `copy`, and
    a `List` of such values, or of a `Dict`'s `d.K`, must be destroyed
    explicitly (`co_de_member`, `co_me_deque`, `co_me_dict`, `co_me_set`).
    A method of a collection that needs more of its elements than that is
    `unprovenConstraint`, with an open parameter (`eo_*`) as with a `T` whose
    bounds are too weak (`eb_*`): `pop`, `reverse`, `reserve` and `swap_elements`
    of a list need `Movable`; `clear`, `shrink` and a variant's `set` need
    `Deinitable`; `copy`, and `values` and `get` of a `Dict`, need `Copyable`.
    `len`, a loop and `append` need nothing. `==`, `in`, `count` and `index` need
    `Equatable` (`es_*`): they are unproven for a `T`, and `violatedConstraint` for a type
    that lacks it. A value of another type is a `typeMismatch` before that:
    `1 in xs` with `xs: List[T]`.
    `d.pop(k)` gives the value and destroys only the key, so it needs `Deinitable` of `K` alone, and the value
    that it gives needs it when nothing takes it; `d.pop(k, v)` needs it of both (`po_*`, `ne_e*`, `eb_125`).
    The methods of a `Set` that compare it need nothing more than `Copyable` (`ne_h*`, `bj_12` in
    [dict](../dict/README.md)). A `Variant[Int, T]` can be asked for its type and its `Int` whatever `T` is
    (`eb_141`, `eb_142`, `ne_f*`). A bare collection as the type of a parameter says of no element that it can be
    destroyed, a `Counter` neither, while `Counter[_]` does (`lb_co_var`, `ne_c*`).
    So `c + c`, `+c` and `c.copy()`, which make another counter, are unproven for a bare `Counter` (`ok_*` in
    [counter](../counter/README.md)).
    **A signature proves what its types ask.** `Dict[K, V]` asks that a `K` can be moved, compared and hashed and that
    a `V` can be moved; `Set[T]`, `Deque[T]`, `LinkedList[T]`, `Counter[T]` and `BinaryHeap[T]` ask for something too. In the type
    of a parameter or a result, inside another type and in a function type as well, a `T` whose bounds and `where` do not give
    it is `unprovenConstraint` (`sg_*`, `ne_d*`, `ne_e00`, `eb_149`). Every other error of the signature comes
    first: an unknown name later on, a repeated name, a `deinit` (`sg_a3b`, `sg_b0b`, `sg_b4b`). In a body and in a field it is a
    `typeMismatch` (`sg_a7`, `sg_b4`).

### With `reflect`, `type_of` and `where`

23. **They see one type.** In `def f(x: P)`, `type_of(x)` is `P[x.a, x.b]`, which
    only an argument of the same type is (`to_*`), and a `where` of `f` or of a
    method may ask about `x.a` and `x.T`. The body proves the `where` of a method
    that it calls from that of `f` and from what the type of `x` gives, `n = 3`
    for a `W[_, 3]` (`wh_*`).
24. **`reflect[P[3, _]]` is a `typeMismatch`**, as for any type parameter, and
    `reflect[P[3, _][4]]` is none (`rf_*`).

### With operators, subscripts and calls of a struct

25. **Methods that the language calls** take open types too: `a + b`, `b + 1` by
    `__radd__`, `a += b`, `a[b]` and `a(b)` find the parameters from their
    arguments, and the closest declaration wins as for functions (`op_*`,
    `call_*`, `it_open`).
26. **An argument that does not tell a parameter that its type names** is the
    `typeMismatch`, as `3` is for an `F[k]` (`unfit_*`). A parameter that no
    argument's type names is an `arityMismatch`, unless an argument is wrong
    (`missing_*`).
27. **A setter that does not fit** leaves `f[i] = v` to the getter: without a
    `__getitem__` that is the error, and with one `v` must have the type that it
    gives (`setter_*`).

### A number type that a condition chooses

28. `DType.uint64 if W else DType.uint32` is one of its arms once `W` is known,
    in a constant, in the brackets of a type and in the parameters of a
    method (`cd_*`). So `Scalar[K]` for `W = False` is `UInt32`, and takes
    one with no conversion (`cd_field_false`, `cd_function`, `cd_literal_test`).
    - In the body that all values of `W` share, the type is a third one,
      which neither arm converts to (`cd_body_mix`), unless both arms are the
      same (`cd_same_arms`).
    - The arm that is not chosen is checked too (`cd_bad_unpicked`), and
      the test may not use a variable (`cd_running_test`).
    - What a call gives stays unknown: with `comptime K = pick(False)`, a
      literal becomes a `Scalar[K]`, but no `UInt32` does (`cd_called*`).

`random_*` are 50 of 750 random programs that bind the parameters of a random
struct in one to three steps. The rule told the result of all but one, which
is the bug below.

## A likely compiler bug

With a default that depends on a parameter that has a dependent default itself,
`struct S[a: Int, b: Int = a + 3, c: Int = b + 2]`, the open type `S[_]` does
not accept `S[1]`, although `S[k]` does for a parameter `k`. It is recorded in
`docs/conformance/compiler-bugs/issue-2052-chained-default.json`, and no probe
has this form.

## Errors with no class

`P[..., 3]` and `P[..., ...]` (`al_dots_first`, `al_dots_twice`), `_` and `*_`
for a variadic parameter (`va_tuple_part`,
`va_tuple_star`), and `//` at the start or twice (`io_first`,
`io_two_slashes`) are errors of syntax. All but `va_tuple_part` are in
`tests/parse/comptime.cases.json`, with the line of the error.

## What the model does not do

The probes in [behind.json](behind.json) need:

- `List[T](capacity=n)` with `T: AnyType` (`lc_any*`, #2501);
- `{1}` as a `Deque`, a `LinkedList` or a `Counter` (`co_*_set_literal`, #2501);
- another class of the error (`ar_self_typed_open`,
  `io_not_only_bad`), or a class at all where the model finds
  an error of syntax (`al_arg_dup_kw`, `co_ov_list_kw` and the section above).

## Probes

`al_*`: names for open types and functions; `pa_*`: constants with
parameters; `ar_*`: types of arguments; `pp_*`: of parameters; `va_*`:
variables and calls; `sv_*`: `*ns` and `*Ts` of a struct; `tp_*`: `Tuple[*Ts]`;
`fd_*`: fields; `io_*`: `//`; `un_*`: empty brackets;
`ne_*`: functions inside functions, and constants of a block; `cd_*`: number
types that a condition chooses; `co_*`: generic
types of the library; `eo_*`, `eb_*` and `es_*`: what their methods ask of the elements (rule 22); `rf_*` and `to_*`: with `reflect` and `type_of`; `wh_*`: with
`where`; `op_*`, `call_*`, `setter_*`, `unfit_*`, `missing_*`: methods that the
language calls; `bc_*`: bare types of the library called with nothing.
