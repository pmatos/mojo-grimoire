# Feature: value parameters

A feature of the rule loop (#1814)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
parameters of a function that hold a value, as in `def f[n: Int]()`, when
two parameter values are the same, which decides whether `P[a]` and `P[b]`
are one type, and the conditions on parameters that `where` states. The rule
of the whole feature starts in [comptime](../comptime/README.md):
compile-time code does what the same code would do at run time.

## Rule

### Parameters

1. **A parameter is a constant of its function.** In the body it can be used
   wherever a constant can: read, in a constant, as another parameter, in a
   type (`par_basic`, `par_param_pass`, `par_const_pass`, `par_type_value`).
   It is not a place, so it cannot be assigned or passed `mut`
   (`par_assign`, `par_aug`, `error_mut_const_param`). It may have any type
   a constant can have: `Bool`, `UInt8`, `Float64`, a string, a list, a
   struct, a function (`par_bool`, `par_u32`, `par_float`, `par_str*`,
   `par_list*`, `par_struct*`, `par_fn_param`).
2. **The body is checked once, called or not**, with the parameter standing
   for an unknown value (`par_body_err_uncalled`, `par_body_err_neq`). A
   condition does not change what the parameter is: under
   `comptime if n == 3:`, `Array[Int, n]` is still not `Array[Int, 3]`, and
   under `T == Int` a `T` is not an `Int` (`narrow`, `narrow_type`,
   `narrow_eq`). It can prove a claim, such as that `T` is `Writable`
   (point 9). The function then runs as one copy for each set of values.
   Errors that need the value are those of point 10 of
   [comptime](../comptime/README.md) (`par_body_oob_*`).
3. **Binding.** `f[a, b](x)` binds its values as a call binds arguments
   ([keywords](../keywords/README.md), #1740): from left to right, then by
   keyword, then defaults, which may use earlier parameters
   (`par_default*`, `par_kw_*`). `*` starts those given only by keyword and
   `*ns` takes any number (`par_star*`, `par_variadic`). Those before `//`
   are never given in the brackets (`par_infer_only`).
   - A parameter without a value is *inferred* from the types of the
     arguments, as `n` is from `x: Array[Int, n]` (`par_method_infer`,
     `par_infer_*`). The type that the context expects infers nothing, and
     nothing is solved: an argument for `P[n + 1]` gives no `n`
     (`type_infer_expr`).
   - In a call of a function, a parameter that the brackets do not give, by
     `_` or by leaving it out, is also told by the type of the value of a later
     one: `f[_, 3]()` and `f[v=3]()` for `def f[T: AnyType, v: T]()`. It must
     meet its bound (`tl_*`). A list literal tells the type of its elements (`list_literal_*`). A struct does not take `S[_, 3]`
     (`tl_struct_open`).
   - A default value that the call uses tells a parameter by its type (`da_*`), also
     where it names a parameter in brackets that has no value yet: for `a: X = n + 1`
     with `n: Int = 3`, `f()` finds that `X` is `Int` before it takes `3` for `n`.
     But where the type itself names one that nothing *before* the default value has told,
     as `T()` or `Array[Int, n](fill=1)` does, that type fits no `X`: the call is `typeMismatch`, even if a
     default or a later argument gives a value (`da_type_default_told_later`, `da_told_*`).
     Beside the same type, `a: Array[T, n]` or `a: T = T()`, it tells nothing. A word in a text, a
     member, a method and the name of an argument, `h(T=2)`, name no parameter.
   - A default value need not have the type that a call gives its parameter, unless the call uses it:
     `f("z")` is right for `b: X = make(4)`. A declaration compares no default value with a type
     that names a parameter, `a: Scalar[dtype] = Int8(3)` or `Scalar[Self.dtype]` in a struct (`ds_*`), except a literal in brackets or braces: no `X` has
     an initializer for it, so `a: X = [1, 2]` is `noMatchingInit`, called or not (`dk_list_*`, `dk_set_n`). The name of a
     function there, `a: X = g`, is `typeMismatch` (`dk_function*`), but a `lambda` tells `X`.
   - A value converts implicitly to the parameter's type
     (`error_implicit_conv_param`, `error_u8_param`). It must be a constant
     (`par_var`, `par_arg`). A type for a value, and a value for a type, are
     rejected (`par_type_wrong`, `par_value_is_type`).
   - Overloads may differ in their parameters only (`par_overload*`).
   - If a name has several declarations and none fits a call, the error is
     `noMatchingInit`, whatever is wrong with each: the number or type of the
     arguments, what stands in brackets, or a claim (`nf_*`). An argument that
     is an error itself comes first (`nf_unknown_first`). So it is for brackets
     on several functions that take none, and `noMatchingMethod` for methods. On a
     single one they are `arityMismatch` (`nb_*`).
4. **Names.** The parameters and the arguments of a function share one
   scope with the top level of its body, so a repeated name is `duplicate`
   (`par_shared_name`, `par_dup_param`, `error_local_shadow_param`,
   `error_method_*_shadow`). An inner block may use the name again
   (`error_local_shadow_param_in`, `error_ctfor_shadow`).
5. **As a value**, `f[3]` is a function (`par_fnval`, `par_pass_as_arg`).
   With a parameter still open, only a constant can hold it
   (`par_fnval_unbound`, `par_fnval_unbound_ct`).
   A constant with parameters is no value before the brackets give them, so
   with `comptime c[n: Int]: Bool = n > 1` both `c(3)` and `c[3]()` lack
   `__call__`, an error after those of the arguments (`cc_*`).
6. **The first error of a call** with brackets is the first of these that
   applies (`error_param_*`, `error_params_*`, `error_two_params_bad`,
   `error_unexp_*`, `error_type_*`, `error_dyn_*`):
   1. an unknown name in the brackets, then in the arguments;
   2. too many or missing arguments, or an unknown keyword argument;
   3. too many parameters, or an unknown keyword parameter;
   4. a parameter given a value of the wrong type or one that is not
      constant, from left to right;
   5. an argument that does not convert;
   6. a parameter with no value.

   When the brackets hold an error of point 3 or 4 and only names, literals and types, the
   errors inside each argument come before it, such as an unknown name, a wrong operand or a
   missing member, and so does an argument that is a function without its brackets
   (`bracket_order1_*` to `bracket_order3_*`). A wrong bracket of any other form, such as `f[k + 1](nada)`
   with a variable `k`, comes before the arguments (`bracket_order1_c1` to `c3`), and so does each wrong
   bracket of a struct (`bracket_order1_a6`).

   Creating a struct reports 4 in the same way, and 2, 5 and 6 as
   `noMatchingInit` (`error_struct_*`).

### Equal values

7. **Two parameter values are the same** when their normal forms are.
   `P[a]` and `P[b]` are then one type (`same_*`, `type_*`). The normal form
   of an `Int` is a polynomial:
   - `+`, `-` and `*` are computed, reordered and multiplied out, wrapping
     as `Int` does: `(n + 1) * 2` is `n * 2 + 2`, `n - m + m` is `n`,
     `n * 0` is `0` (`same_dist*`, `same_cancel`, `same_nm0`,
     `same_bigK`). `n << 1` is `n * 2` (`same_shl`).
   - `/` of two known numbers is computed and cut towards zero: `n / 2` is
     `2` for `n` = 5 and `-2` for -5, though the value of `5 / 2` at run time
     is `2.5` (`dv_cut`, `dv_negative*`, `dv_order*`, `dv_u8`). By zero it
     stays opaque (`dv_zero`, `dv_two_zero`). Two literals are divided
     exactly: `7 / 2` is `3.5` (`dv_literals*`).
   - `&`, `|` and `^` ignore the order; `n & n` is `n`, `n & 0` is `0`,
     `n | 0` is `n` and `~~n` is `n`. But `n ^ n` is not `0`, and a unary
     minus is opaque on a parameter: `-(-n)` is not `n` (`same_xor_self`,
     `same_neg*`, `same_inv_neg`).
   - Everything else is *opaque*: it equals only the same operation on
     values with equal normal forms. So `sq(n + m)` is `sq(m + n)` and
     `n // 2` is `n // 2`, but `sq(3)` is not `9`, `K // 2` is not `3`,
     `min(n, m)` is not `min(m, n)` and `n ** 2` is not `n * n`
     (`same_fn_*`, `same_K_*`, `same_min_*`, `same_sq`).
   - A constant stands for its expression (`same_C_fn*`), and `P[n].m` for
     the expression of `m` (`same_P*`). On literals every operator is
     computed (`same_lit_*`).

   Values of other types are the same when they are equal literals
   (`type_same_instance_*`).

### Claims: `where` and `conforms_to`

8. **`where c`** after a signature or in the head of a struct makes `c` a
   condition of the use: `def f[n: Int]() where n > 0`. `c` is written with
   parameters and constants only (`where_fn_dyn`). It is checked where `f`
   is called, or the struct named, after everything of point 6
   (`where_order_*`):
   - known to be true ([comptime-if](../comptime-if/README.md), point 6), or
     *proved* there: accepted;
   - known to be false: `violated constraint`;
   - otherwise: `lacking evidence`, even when the value of `c` could be
     computed, as for `K // 2 > 0` (`where_call_*`, `where_mod_lit`).

   A method's `where` is checked where it is called, so `S[-3]` may have a
   method that it cannot use (`where_method*`). Overloads may differ in
   `where` (`where_overload`), but one without it is as good as one with it,
   so the call is ambiguous when both fit (`where_overload_plain`).
   There may be several, `where a where b`, and all must hold (`w_fn_two`,
   `w_struct_two`). A claim may carry a message for its error, a string
   literal: `where (a > 0, "text")` (`q_msg*`).
   A trait may be conformed to under a `where` (`where_cond_conf*`), by the
   rule of [conditional-conformance](../conditional-conformance/README.md).
9. **What proves a claim** at a place is: the `where` of the function and of
   its struct; the condition of each `comptime if` or `elif` whose branch
   holds the place; the opposite `not c` of the conditions before it, in an
   `elif` or `else` branch, where an `and` or an `or` tells less (point 11);
   and each `comptime assert` before it in the same block or in one around it
   (`where_forward*`, `where_in_*`, `where_after_assert`,
   `where_assert_in_block`). A run-time `if` proves
   nothing, nor does a `comptime if` whose branch returned, for what follows
   it (`where_in_rt_if`, `where_after_if_return`, `narrow_conf_after`).
   The `where` of a function, a method or a struct holds in its own signature
   and in the types of the struct's fields and methods too, wherever it
   stands: `def make[n: Int]() -> S[n] where n >= 0`, for a struct `S` that
   needs `n >= 0` (`sg_*`). There the bounds of one parameter are proved
   together, though. With `struct W[E: Writable & Copyable]`, a result or a parameter `W[T]`
   needs both from the bounds of `T`, or both from what the `where` claims
   beyond those: `def f[T: Copyable]() -> W[T] where conforms_to(T, Writable)`
   is `unprovenConstraint`, also with a second claim of `Copyable`, and with
   `conforms_to(T, Writable & Copyable)` it is fine (`sh_*`, `si_*`). In a body,
   in a call and in the fields of a struct it does not matter where they come from.
   `conforms_to(T, Writable)` is such a claim, and with it proved a `T` can
   be used as `Writable` (`narrow_conf*`).
10. **Proving is comparing.** A claim is proved by an equal one, with these
    steps and no arithmetic beyond the normal form (`prove_*`):
    - `a and b` is proved when both are, `a or b` when one is or when the
      whole is known. Each part of a known `a and b` is known.
    - `a < b` is `b > a`, `a == b` is `b == a`; against a number `n > 0` is
      `n >= 1`; `not (a == b)` is `a != b`, `not not a` is `a`, and
      `b == True` is `b`.
    - A single claim whose opposite is known is false, and so are an `and`
      with a false part or with parts that contradict each other, and an
      `or` with only false parts. The opposite of a whole `and` or `or` is
      not used in this way. Where the known claims contradict each other,
      everything is proved, as under `n == 0` and `n == 2`
      (`prove_contradict_eq`).
    - Equalities are followed: `m == n` and `n == 0` prove `m == 0`, and
      `m == 0` makes `m == 1` false. But it does not prove `m != 1`
      (`prove_eq_*`).
    - A known `a or b` does not prove `a or b or c` (`prove_or_more`).
    - Nothing more: `n < m` does not prove `n <= m`, `n >= 5` does not prove
      `n >= 3`, `n == 3` does not prove `n > 2`, `n - m > 0` does not prove
      `n > m`, and `not (n < 2)` does not prove `n >= 2`. So after
      `comptime if n <= 0:` the `else` does not know `n > 0`
      (`where_in_else`).

11. **After an `and` or an `or`**, an `else` or `elif` branch does not know
    the opposite of the condition. It knows that the condition is *denied*
    (`prove_else_*`):
    - The denied claim is false, but its opposite is not proved.
    - With `a or b` each part is denied. With `a and b` a part is denied once
      the other is true, and then as if it were the whole condition. An `and`
      that holds an `or` tells nothing before that, and that this `or` is
      known does not make it true here; a known part of it does.
    - That `a` is denied proves `not a` for a `Bool`, and `n != m` for an `a`
      of the form `n == m`. It does not prove the opposite of `n < m` or
      `n > 0`, of `not b` or of `n != m`. But that `not (n > 0)` is denied
      proves `n > 0`.
    - It contradicts a claim known to hold, and then everything is proved.

    The model, which applies points 9 to 11, gave the right one of the three
    results for 1,359 of 1,360 random claims under `if`, `elif`, `else` and
    `assert`, 400 of them fresh, and for 299 of 300 under nested `comptime if`
    alone. In one of the two others, the compiler does not see that
    `x and not x` is false when `x` is an `or`. In the other, an `else` after
    `n < 0` and `n < 2` does not know `not (n < 0)`. Two `Bool`s compared with
    `==` differ too: when `b == c` is known to be false, the compiler reports
    it as not proved. `prove_random_*` are 42 more.

## Probes

- `par_`: parameters; `error_`: the first of two errors, declarations and
  names; `type_`, `same_`: equal values. `same_NAME` assigns a `PP[a]` to a
  variable of type `PP[b]`, where `K` is a constant of type `Int`.
- `narrow*`, `where_`, `prove_`: claims. `prove_NAME` needs one claim under a
  `comptime if` of another; `prove_random_N` are random ones. `sg_`, `sh_`, `si_`,
  `sj_`: the `where` of a declaration in its own signature. `dv_`: `/` in claims.
- `kt_`: the type of a parameter in brackets that needs a constant or a part of its own struct.
- `string_*_for_static`: a `String` known at compile time converts for a `StaticString` parameter.

## Status

As in [comptime](../comptime/README.md#status). This folder holds 861 probes.
The model is behind on 11 (`behind.json`, #2501). Two are of point 3: a type parameter
that only a conversion tells, `g(3)` for `x: Optional[T]`, in a program with
compile-time code (`da_converted_optional`), and the class of the error of `{"a": 1}` for a
`Dict[String, X]` (`da_dict`). Others are the `kt_*`, as in `comptime N = dim(3)` and
`def f[v: SIMD[DType.int32, N + 1]]()`, and a field whose type needs a constant that a static
method of its own struct gives (`kt_own_field*`).
The compiler crashes on `a: X = Scalar[dt](3)` with `dt: DType = DType.int8`
([the draft](../../../docs/conformance/compiler-bugs/issue-2508-default-dtype-crash.json)), and so no probe has it.
A constant with a parameter that is a type may hide one of the file with the same name. The model calls it a `duplicate` (`hc_type`); with a number it is right (`hc_number`).
A function with parameters that is never called is checked all the same: a part of a value that is destroyed
out of its middle is an error there too (`par_part_uncalled`, `sp_*`).

The probes leave out the forms `f[True, 3]` and `f["a", 3]`, which the model
could not print when they were written. The Lean tests in
`MojoGrimoireTest/Print/Comptime.lean` have them.
