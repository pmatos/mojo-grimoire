# Feature: `*args`, packs and `**kwargs`

A feature of the rule loop (#1917)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
parameters that take any number of arguments. How such a function takes part
in the choice of an overload is in
[variadic-overloads](../variadic-overloads/README.md). How arguments bind to
the parameters beside `*xs` is the [keywords](../keywords/README.md) feature
(#1740), whose `vr_*` probes belong here too.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was:

> A call that gives `n` arguments to `*xs: X` is a call of the function that
> has `n` parameters of type `X` in that place, with the same convention.

It was tested on 140 random calls of a function with `*xs` against the same
function with fixed parameters: all 140 print the same. A sample is recorded
as `random_*`. The differences are rule 3 and the order of the conversions in
rule 1. The model was then compared with the compiler on 360 random programs
that do everything of rules 1 to 4 (`random2_*`), and all agree.

### `*xs: X`

1. **Passing.** All arguments of the call are evaluated in the order of the
   text. Then those for `*xs` are converted to `X`, each by itself, and copied,
   and only then the others, in the order of their parameters: `f(1, 7, A(8), 9)`
   for `def f(l: A, *xs: A)` makes `A(8)`, `A(7)`, `A(9)` and last `A(1)`
   (`co_*`, `rd_order`, `rd_conv*`). A receiver still comes first. Read (or `imm`), `var` and `mut` are
   allowed, and mean for each argument what they mean for one parameter:
   `var` copies a place and takes an owned value (`va_var*`), `mut` needs
   places that can change (`va_mut_lit`), and no two of them may overlap
   (`va_mut_same`, `va_mut_two_elem`, `ex_*`). `ref`, `out` and `deinit` are
   not allowed. In a generic function the first argument fixes `X`, and with
   no argument it must be written (`ge_same*`).

2. **What `xs` is.** A `VariadicList[X, owned]` that the function cannot
   assign to, copy, return a reference into or pass on as one argument
   (`va_imm_assign`, `er_reassign`, `ty_copy*`, `rt_ref*`, `sp_pass`). It
   has:
   - `len(xs)`, and `xs[i]` for an `Int`, a place: `mut` elements can be
     changed, and so can `var` ones (`va_mut`, `va_var_mutate`). The index is
     not checked, as below;
   - `for x in xs` and `for ref x in xs`, which copy nothing, and
     `for var x in xs`, which copies each element, so that it needs a type
     that copies implicitly, even with `xs^` (`rd_T_iter*`, `lt_forown*`);
   - comprehensions, and `print(xs)` as a tuple, `(1, 2)`, when `X` is
     `Writable`, and `repr(xs)` as `VariadicList[Int]((Int(1), Int(2)))`
     (`ty_compr`, `ty_print*`, `pr_*`);
   - `consume_elements`, which gives each element away in turn
     (`lt_consume`).

   It has no slices, `in`, `==`, truth value, `copy`, and does not go into
   `List(…)`, `enumerate`, `zip`, `reversed` or `max` (`ty_*`).

3. **Deaths.** Read arguments belong to the caller and die there, newest
   first, as for fixed parameters (`rd_T*`). The elements of `var *xs` live
   and die *together*: after the last use of `xs`, or at the start if the
   body never uses it, newest first (`va_var_unused`, `lt_*`). `_ = xs^` and
   `for x in xs^` are uses of `xs` like any other, after which it still has its
   elements, while `var ys = xs^` leaves it without a value, and `xs^` is an
   error when `xs` is not `var` (`lt_use_after*`, `lt_xfer*`). Fixed `var`
   parameters each die after their own last use. An element assigned to
   destroys the old value then (`va_var_assign`).

4. **Passing on.** `g(*xs)` gives all the elements to a `*ys` of the same
   kind (`sp_fwd`). That is all: nothing else may stand in `*ys`'s place
   beside it, and a `List`, a tuple or a function with fixed parameters
   cannot be used so (`sp_*`). A candidate with fixed parameters is not
   considered at all, even when `xs` has as many elements
   (`sp_unp_overl_mixed`, `su_a35` to `su_a39`). Errors in the arguments come
   first (`su_a1` to `su_a4`). The kind includes the convention: a `mut *xs` does
   not go to a read `*ys` (`sp_unp_read_of_*`).

5. **Beside it.** Parameters after `*xs` are keyword-only (`er_after`,
   `er_star_slash`). `*xs` works in methods, `__init__` (`@implicit` too),
   `__getitem__`, `__setitem__` where the assigned value is the last
   parameter and must convert to what the getter gives (`in_x_*`), `__call__`, nested functions and lambdas (`in_*`, `nf_*`), but
   not in `main`, which takes no parameters. A trait's `*xs` needs `*xs` in
   the struct (`tr_var*`), and `def(*Int) -> Int` is the type of such a
   function (`fv_*`).

### Packs: `[*Ts: Trait](*a: *Ts)`

6. Each argument has its own type, which must implement the trait. The types
   can be written, `f[Float64, String](1, "x")`, and then the arguments
   convert (`pk_explicit*`). `*a: Some[Trait]` is *one* type for all the
   arguments (`pk_some*`), and a bare trait is no type here (`pk_star_no`).

7. `len(a)`, `a[i]` for an index known when the program is compiled, so
   inside `comptime for i in range(a.__len__())` (`pk_basic`,
   `pk_constidx*`, `pk_dynidx`). There is no loop over the values themselves
   (`pk_for`). `Ts[i]` is the type of `a[i]`, also as a result type, and `len(Ts)`
   and `Ts.length` are constants (`pk_t_*`). Two elements are two places for
   exclusivity (`pk_m_*`). `print(a)` writes `(1, x)`, and `repr(a)` the types too
   (`pk_p_*`). `a` as a whole can be named again (`ref b = a`), moved when it is
   `var`, and given to a generic function (`pk_a_*`). `print(*a)` and `String(*a, sep=", ")` pass it on, and so does
   `g(0, *a, *a)` to another pack, among other arguments (`pk_fwd`,
   `pk_print`, `pk_string*`). `pk_recur` takes the first off with a function
   `f(first, *rest)`. What takes `*a` must have the same ownership: a `var` pack
   goes on as `*a^` and to a `var *b` only (`pk_u_*`, `pk_s_*`).

8. Conventions and deaths are those of rules 1 and 3 (`pk_T*`, `pk_mv`,
   `pk_mut*`), and also here the arguments for `*a` are copied before the others
   (`co_pack_*`). They can be destroyed whatever the bound is (`lt_ex5`, `lt_ex6`).
   One thing differs: the compiler destroys the elements of a `var *a` before the
   call that is the last to use one of them runs, so that call reads a destroyed
   value. That is a likely bug, with a draft
   ([issue-1917-owned-pack-element](../../../docs/conformance/compiler-bugs/issue-1917-owned-pack-element.json)).
   No program that shows it is recorded.

9. `[*ns: Int]` takes values between the brackets: `len(ns)`, `ns[i]`, a
   loop when the program runs or is compiled, `print(ns)` (`vp_*`, `pr_params`). They have
   no `in`, `==` or truth value, and do not go into `List(…)` (`bv_*`).
   `g[*ns]` and `g[*Ts]` pass all of them on, and must be all that the parameter
   takes (`sb_*`).

### `var **k: X`

10. **What `k` is.** `k` is a `StringDict[X]` that the function owns, with the keywords
    as keys in the order of the text (`kw_basic`, `kw_order`). `var` must be
    written, and `**k` comes last. Signatures and
    expressions can name the type only after `from std.collections import StringDict`
    (`km_new*`, `km_ret`). It is a dictionary from
    `String` with fewer members: `k[x]`, `pop`, `popitem`, `find`, `in`, `len`, loops over
    it, `keys()`, `values()` and `items()`, `copy()` and printing. It has no `get`,
    `update`, `clear`, `==`, `|` or truth value (`ko_*`). `k["a"]` raises a
    `DictKeyError` for a missing key (`kw_missing`). The hash of a key is FNV-1a on its
    UTF-8 bytes, which decides the order of the deaths (`kx_*`).

11. **Binding.** `k` takes every keyword that no parameter took, *and* one whose
    parameter a positional argument has filled: `f(1, a=4)` for
    `def f(a: Int, var **k: Int)` gives `a` 1 and `k` one entry
    (`kw_twice`, `kw_fixed`; `issue-1740.json`). It can stand beside `*xs`, in methods,
    initializers, `__call__` and generic functions (`km_*`, `kc_*`). In
    `[X: K](var **k: X)` the first of its arguments fixes `X`.

12. **Moves and deaths.** The arguments for `**k` are evaluated in the order of the
    text and converted as others are. Then the body begins: for each in turn, the value
    moves into an entry, and the entry into the table (`kw_MV`). A place is copied first
    (`kw_T_place`). The dictionary dies as one value, after its last use (`kw_T*`), or at
    the start if the body never uses it, before the parameters to its left.

13. **Passing on.** `f(**d^)` gives a whole `StringDict[X]`. No other keyword for `**k`
    may stand beside it, it fills no other parameter, and without `^` it would be an
    implicit copy, which the type does not allow (`kw_fwd*`, `kc_fwd*`, `ua_*`). A `Dict`
    or a literal cannot be used so (`kc_dict*`, `ua_wrong*`). A subscript takes `**d^` too,
    `s[**d^]`, but not `*xs`. In `s[**d^] = v` the value goes by its name, so that never
    fits (`si_*`).

    A constant cannot be the result of a direct call of such a function, `comptime n =
    f(a=1)`, but a function that is called for a constant may call it (`ck_*`).

### As a value

14. **The type.** The type of such a function is `def(*Int) thin -> Int`, with a convention
    before the `*` or `var **k: Int` too. `*Int` without a name comes first, and only
    parameters with a name may follow it (`vl_s*`). A value is called as
    the function is, with conversions, names, default values and `*e` (`vl_a*`, `vl_b*`).
    Every value of one type converts to another when only the names of `*xs` and of parameters
    that also take an argument by position differ, or default values are left out. The name of a
    function converts further, as that of any other function does: `raises` may be added, `**k` may
    have another name, and a `read` parameter stands for a `mut` or a `var` one. A variable does not, which is
    the class `typeMismatch` also where initializers or functions are chosen (`fc_bn_*`, `fc_bv_*`, `fc_xf_*`, `fc_xo_*`).

    Where there is a `*xs`, that further conversion is chosen and then fails, because the function would give all
    of `*xs` on as one value: `typeMismatch`, or `immutablePlace` for `mut *xs` (`vl_d11`, `vl_j17`, `fc_wn_*`, `fc_wc_*`,
    `fc_wl_*`). That is a likely bug, with a draft
    ([issue-1917-variadic-conversion](../../../docs/conformance/compiler-bugs/issue-1917-variadic-conversion.json)).
    Only a type with the same convention of `*xs` is chosen at all.

    Two types of functions with `*xs` are never the same as parts of a third function type, though the text is the same. So
    `f` with the parameter `a: def(*Int) thin -> Int` converts to its own type written out only as a name does,
    and a variable that holds it does not. With `*a` of that type it does not convert at all, and with `a: List[def(*Int) thin -> Int]`,
    another collection of them or `**k` the conversion is chosen and then fails (`vl_c20`, `fc_ne_*`, `fc_nt_*`, `fc_nb_*`).
    Two functions of such a type can still take turns in one variable without a written type (`fc_bk_n_*`, `fc_ni_*`).

    **As a bound.** `[F: def(*Int) -> Int]` takes a name, a constant and a value whose type is such a parameter, with
    the conversions of a name, but the convention of `*xs` must be the same (`fc_wb_*`, `fc_xb_*`, `fc_bk_*`). It takes no variable, parameter or field that
    holds a function of a type `def(…) thin`, not even with the same parameters, and with or without `*xs` (`fc_bv_*`).

15. **A move more.** A `var` parameter takes a variable given at its last use
    as it is. Not so where the call makes a place for the argument: for `var *xs` and
    `var *a: *Ts`, in any call, and for every `var` parameter in a call through a value of a
    function type. There the variable is moved, which runs its move
    initializer, in its turn among the copies (`vl_d1` to `vl_d5`, `vl_e*`, `vl_h*`). `x^`
    runs none, nor does an argument for `**k`, nor a call of a closure, of a struct's
    `__call__` or of a function whose type is a parameter (`vl_d3`, `vl_e19`).

16. **Two functions in one place.** The name of a function has a type of its own, with the names and default
    values of its parameters. It converts to a type `def(…) thin`, never the other way. So
    `f if c else g` needs the same names and defaults in both, unless a declaration or an assignment
    gives the type, or only one may raise. Beside a variable the name converts (`vl_j*`, `fm_t_*`).

    The elements of a list find their type in the same way, from the left: the type so far and
    that of the next element give one type (`fl_*`, `fm_l_*`). If only one of the two converts to
    the other, the other is the type. Of two that convert to each other it is the one that is
    not the type of a name. Then each element must convert to the last type, and what converted on
    the way may not: `[f, x, r]` with a variable `x` and a name `r` that raises is an error
    (`fm_l_f_x_r`). A function taken out of a list by a loop or by
    `List(l)[i]` has a type of its own that has no call (`vl_b13`, `fl_n1`).

### Parameters without a type

17. Only the first parameter of a method may have no type. Any other is an error of the
    signature, in its place among those of the other types, and before all errors in bodies,
    also for a later `self`, `*a`, `var **k` and `a=1` (`nt_*`). In `lambda` see
    [closures](../closures/README.md).
18. **Brackets without a call.** `g[Int]` and `x.m[Int]` are `typeMismatch` when they give nothing for
    `*Ts` and a parameter before it has a default value (`function_default_left`, `method_default_*`,
    `static_default_left`).
19. **Overlap.** An argument for `*a: *Ts` is borrowed whatever its type is, a number too: `g(x, Pointer(to=x))`
    is `argumentExclusivity` (`pack_*`). It is not for `*a: Int` (`list_same_twice`).

## Errors

`*e` or `**e` in a call that cannot take it has the class `badUnpack`: for fixed
parameters, beside other arguments for `*ys`, and in `print(*xs)`
(`sp_unp_*`). With several declarations of the name, for a construction and for a
function of the library, it is `noMatchingInit` (`su_*`).

These rejections are part of the rule but not recorded. The first three are
errors of the declaration's text, which the model gives as syntax errors
(recorded in `tests/parse/`), and so are those of `**k`.

| Program | Compiler's message | Class |
| --- | --- | --- |
| `*a: Int, *b: Int`; `*a: Int, *, b: Int` | cannot have two '*' markers in the same argument list | syntax error |
| `*a: Int = 3`; `*self` | variadic arguments must not have defaults; 'self' argument must not be variadic | syntax error |
| `out *a: Int`; `ref *a: Int` | 'out' convention must not be variadic; TODO: variadic isn't supported with 'ref' convention yet | syntax error |
| `**k: Int` | variadic keyword arguments only support the 'var' convention | syntax error |
| `var **k: Int, b: Int` | '**' marker must be at end of argument list | syntax error |
| `*a: *Int`; `a: *Ts` | pack argument type list must reference a variadic list; variadic unpacking with '*' requires a variadic argument | syntax error |
| `[*ns: Int, *Ts: K]`; `[*Ts: K = Int]` | cannot have two '*' markers in the same parameter list; variadic arguments must not have defaults | syntax error |
| an argument whose type lacks the pack's trait | an element of 'a' with type 'M' does not conform to trait 'Writable' | `typeMismatch` |
| `*a` for a pack with another bound | cannot unpack a pack of type 'Writable' into a call that expects a pack of type 'Copyable' | `typeMismatch` |
| `g[5, *ns]` | invalid unpack in non-variadic parameter binding | `badUnpack` |
| `def main(*a: Int)` | 'main()' does not accept parameters; remove the square brackets | `noMain` |
| `f[Int](1, "x")` | expected 1 element in variadic pack, got 2 argument values | `arityMismatch` |
| `f` with `*a` for a type `def(Int) -> Int` | expected at most 0 compile-time parameters, found 2 | `typeMismatch` |

## A pack in a function type, and as a value

- **`def(*a: *Ts) thin -> R`** is the type of the functions whose parameters have the types `Ts`. In
  `def h[*Ts: Writable](g: def(*a: *Ts) thin -> Int, *a: *Ts)` the function given for `g` tells `Ts`, and
  `g(*a)` calls it (`ft_*`, `fu_*`). Arguments given one by one, `g(a[0], a[1])`, do not fit, since the body does not know
  how many there are (`fu_a`, `fu_f`, `fu_g`).
- **`g(a)`** gives all arguments of a pack as one value of a type of its own, which is `Writable` when each
  argument is, and is not copied implicitly (`pw_*`). A function that owns its arguments may give `a^` (`pw_k`,
  `pw_t`); in another that is `transferFromBorrowed` (`pw_u`).
- **`[f(x) for x in xs]`** and the other comprehensions go over `*xs` as over a list, each `x` a place that
  the caller holds, and no pack can be gone through so (`pv_*`).

## An index out of range

`xs[i]` with `i` below 0 or past the end reads memory that is not part of
`xs`, even with `-D ASSERT=all`. With 1, 2, 3 passed, `xs[4]` prints a number
that changes with each run at `-O0` and crashes at `-O3`, where a `List`
stops with a message. Modular knows it and has decided against a check
(modular/modular#2864, closed as not planned), so it is no draft here, and no
such program is recorded. The model stops the run there, as for an index past
the end of a list.

## Probe families

`rd_` read `*xs`, `va_` the other conventions, `ty_` what `xs` can do, `sp_`
passing on, `pk_` packs, `ge_` generic functions, `vp_` values in brackets,
`in_` special methods, `tr_` traits, `fv_` and `vl_` function values, `fc_` their conversions, `vl_random*` generated programs with them, `nf_` nested
functions, `co_` the order of conversions, `us_` larger programs, `rt_`
returning elements, `ex_` overlap of arguments, `er_`
declarations, `lt_` deaths, `kw_` `**k`, with `kd_` its declarations, `km_` and `kc_`
calls, `ko_` what `k` can do, `ua_` passing `**k^` on, `kx_`, `ke_` and `cv` its moves and deaths, `ub_`
and `rc_` calls of values by name, `rs_` `repr(k)`, `pr_` printing, `random_` generated
calls, `random2_` and `random3_` generated programs, the last with packs, `sb_`
values and types passed on in brackets, `co_lit_` a conversion beside a copy.

## Status

Steps 1 to 3 of #1917 are done, and rules 1 to 17 are modelled
([design](../../../docs/decisions/semantics-variadics.md)). [behind.json](behind.json)
lists the probes on which the model disagrees, by cause:

- the class of an error (`fu_i`, `pv_ad`, #2501);
- the overlap of rule 19 for `a: A` with a type parameter `A` (`parameters_int_and_pointer`, #2501);
- writing all of `*a: Int` in a function with a type parameter (`pw_f`, #2501), and the name of
  the type of a pack (`pw_c`, #2501).

`for mut x in xs` in a comprehension is an error of syntax, so its program is in `tests/parse/`.

A pack given on as one value whose arguments go in registers is written wrongly by the compiler without
optimization: a likely bug, with a draft
([issue-1917-pack-given-on](../../../docs/conformance/compiler-bugs/issue-1917-pack-given-on.json)). No probe
records the shortest such program.
