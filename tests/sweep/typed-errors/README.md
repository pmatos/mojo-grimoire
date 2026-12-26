# Feature: typed errors

A feature of the rule loop (#1918)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
function that says which type of error it raises, `raises MyError`, handlers
for one type, `except MyError as e`, and the type of `e` where a `try` can
raise several. Raising as a way out of a function, with the untyped `Error`,
is the [raising](../raising/README.md) feature (#1593).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that a typed error is a value that the function returns
through a second exit, and that `raises` alone means `raises Error`. Both
held. What had to be found is how a `try` finds the type of its error.

Which handler runs, with what type and after which conversion, was then
predicted for 320 random programs with up to four error types that convert
to each other at random: all 320 as predicted, 127 outputs and 193
rejections. A sample is recorded as `random_*`.

### Raising

1. **The type.** `raises X` takes any one concrete type, `Int`, a tuple,
   `None` and types that cannot move included (`ty_*`). It needs no trait. A
   trait is accepted, but no value converts to it (`rt_y3`, `rt_y7`).
   `Some[…]` or a value is no type here, and there is no list of types.
   `raises` alone is `raises Error` (`ty_error_same`). An alias, a generic type
   with its arguments, a type parameter and an associated type `Self.Er` work
   too (`na_*`, `pa_*`, `tr_assoc*`).

2. **What may be raised.** In a function with `raises X`, each `raise v` and
   each call that raises needs an `X`, or a value that converts to it
   implicitly. The conversion runs where the error is raised or passed on
   (`ra_conv*`, `pr_conv`, `ch_types`). Any `Writable` type converts to
   `Error`, which keeps its text (`ra_toerr*`, `pr_toerr`). `Error` does not
   convert to another type unless that has an initializer for it
   (`pr_fromerr`, `mo_err_nowr`). This is checked in code that cannot run too
   (`ch_iffalse`, `ch_afterret`), as `typeMismatch` in the order of the text.

   What is raised is made as in `var e: X = v`, so `raise [1]` is `noMatchingInit` for `Error`
   too, which has no initializer for a literal of a list, though a list in a variable is
   raised as its text. Braces are the arguments of the call of the type: `var e: Error = {1, 2}`
   and `raise {1, 2}` make `Error(1, 2)`, whose text is `12`, wherever an `Error` is expected (`eb_*`). A constant that is a list is a `typeMismatch` for a struct. In a `try`
   the value has its own type, so `raise {1, 2}` raises the text `{1, 2}` of a set there, and `raise f` of a function is `noMatchingInit` (`rv_*`, `r_*`,
   `ev_*`, `ep_*`, `et_*`). `Error(v)` of a value that cannot be written is `noMatchingInit` (`ec_*`, `er_*`).
3. **`main`** can only raise `Error`: any other type after its `raises`,
   `Never` too, is rejected (below). With `raises` alone an error of another
   type converts, and the program fails (`pr_main_err`, `ch_noraise_main`).

4. **`Never`.** `raises Never` is a function that does not raise, and may be
   called where nothing may be raised (`nv_basic`, `nv_raise_never`).
   `-> Never` is one that does not return: its body must not reach the end,
   and the code after a call of it cannot be reached, so no `return` is
   missing there and a variable needs no value (`nv_ret*`,
   `nv_missing_ret`, `nv_uninit`).

5. **The value.** The error is built in its final place. Passing it through
   any number of callers moves nothing, and its conversion makes a new value
   and destroys the old one (`lf_mv_chain`, `lf_toerr*`, `mo_typed_*`).
   `raise x^` and a bare `raise` move it once for a type with a move
   initializer that can be seen (`lf_local_mv`, `lf_mv_raise_*`). `raise x`
   for a variable is an implicit copy, or none at its last use, and is
   rejected for a type that does not copy implicitly (`ra_var`, `lf_local_t`,
   `lf_param`). In the body of a `try` only the first source of a type, in the
   order of the text, builds the error in its final place. Each later `raise` of
   that type moves it there once, while a call moves nothing (`mv_n*`,
   `mv_p*`). An error moves once through a `finally` that has no handlers. The locals of the function die before the handler starts, as
   for `Error`, and temporaries of the statement that raised too
   (`lf_locals`, `lf_operand*`).

### `try`

6. **What the body can raise** is every `raise` and every call that raises
   and is written in it, outside an inner `try` that handles it, with its
   own type. A `raise` after a `raise`, in a loop that never runs (below) or in
   a `comptime if` that is not taken (`ct_raise_in_if`, `rt_*`) counts, and so does
   the error that a trait or a bound declares, where what is given for it raises
   nothing (`fb_q_*`, `rt_p8`, `rt_p9`). One in
   `if False:` does not (`mg_deadif`, `ud_iffalse*`). A literal raised is an
   `Int` or a `String` (`mg_lit*`).

7. **Handlers with a type,** `except X as e:` or `except X:` for a struct's
   name. Each type of rule 6 goes to the *first* handler, in the order of the
   text, that has this type or one that it converts to, `Error` included
   (`th_*`). So `except Error as e` takes everything that is `Writable`. A
   type that no handler takes is an error at the `try`, also in a function
   that raises: it does not pass through (below).

8. **The handler for the rest,** `except:`, `except as e:` or
   `except e:`, takes the types that no handler before it took, so
   everything where it is alone. `e` has *one* type (`mg_*`, `mo_*`): start
   with the first of these types in the text and take each next one in turn.
   - The same type changes nothing.
   - If exactly one of the two converts to the other, take the one that is
     converted *to*.
   - If both do or neither, take `Error` if both are `Writable`. If not,
     there is no common type and the `try` is rejected, even if the handler
     does not name the error.

   Each error then converts to the type found, and there is no common type if one
   does not (`cc_1`). So with two unrelated types
   `e` is an `Error`, and has only its text (`mg_ab_attr`). The order can
   matter: `mg_three*`, `mo_foldok`.

9. **Dead handlers.** A handler that no type reaches, one after the handler
   for the rest included, is accepted, but nothing has a value in it: not its
   `e`, and no variable from outside, so that using one is `uninitializedUse`
   (`th_unreach`, `th_dup`, `th_conv_first`, `ud_*`, `dh_*`). Only a `read`
   parameter passed in a register keeps its value: a number, a `Bool`, a view, a
   `TrivialRegisterPassable` struct (`dt_*`). The caller goes on using every other
   `read`, `mut` or `ref` parameter, so leaving the function from the handler, or from
   code that only it reaches, needs a value in each: a `return` is
   `uninitializedAtExit`, a `raise` or a call that raises `uninitializedUse`, of the
   first one (`dr_*`, `ds_*`). Without such a parameter, or in an endless loop, it is
   fine. What the handler makes itself
   has a value up to the next point where two ways meet, even if one of them
   leaves the function: after an `if`, a `try` or a `with`, and in and after a
   loop (`dd_*`). So a branch may use it, and the code after the branch may not.
   It has none after a call that may raise either, and nor has the result
   of such a call (`dh_c*`, `dh_h*`). In a
   function with `raises`, inside a `finally` with no other handler around it, a
   `raise` in it is a use of `__error__`, and a `return` leaves
   `__result__` uninitialized (`dh_b*`, `dh_rr*`, `dh_z*`). What it
   leaves does not count where the paths join after the `try`, but a missing
   `return` in it is missing (`fl_ret_dead`). If the body of the `try` raises
   nothing at all, using `e` is allowed, with the type written, or `Error`
   (`ud_none*`), and so is anything else.

10. **The name.** `except NAME:` where `NAME` is not a struct's name but an
    alias or unknown is the old form that binds the error to the name
    (`na_alias_noas*`, `ty_legacy`). An alias needs `as`. The library's
    structs count, `String`, `Bool` and `List` for example, and so do those that the
    file imports, under a new name too (`im_*`). `Int`, `Float64`
    and `StringSlice` are aliases, so `except Int:` calls the error `Int`
    (`nl_*`). A generic struct without its parameters is `unhandledError`,
    but the compiler crashes if the error converts to it, as to `Optional`
    (`issue-1918-generic-handler-crash.json`). Parentheses around a type
    change nothing, `except (EA):` or `except (GE[Int]) as e:`
    (`na_par_*`), but the name of the error has none.

11. **In a handler** `e` is a variable that the handler owns: it can be
    changed, moved away, copied and returned (`lf_*_e`). It dies after its
    last use, or before the handler starts if it is not used (`lf_mv_unused`,
    `lf_mv_noname`). An error converted for the handler that is not used, or
    is given another value first, dies before the one it was made from; else
    the one it was made from dies first (`un_*`). A bare `raise` raises it as it is then
    (`lf_t_raise_bare_mut`), with its own type converted as rule 2 says
    (`fl_rebare_*`), so in a dead handler it is still checked
    (`fl_rebare_dead`). It is a use of `e`, so after `e` was
    given away it is `uninitializedUse` (`bm_t*`, `bm_str`), while `_ = e^`
    gives nothing away (`bm_mv`). It is not allowed in a `finally`
    (`fl_rebare_finally`).

12. **Flow.** Each handler sees the variables as they are at the errors that
    reach *it*: initialized (`fl_init*`), moved away (`fl_moved*`), or alive
    because only that handler reads them (`fl_live*`). This is the rule of
    #1593 with one path for each error.
    In a handler that no error reaches a `break` leaves its loop, but no variable has a
    value after it, as wherever two ways meet there (`di_*`, `dh_c8`).
    When neither an `except` nor a `finally` follows the block of a `try`, that is a syntax
    error at the end of the block. Nothing catches what the block raises then, so
    a call that may raise is an error that comes first in a function that raises
    nothing (`ne_*`, `nf_*`, `fl_noexc_else`).

13. **`finally` and `with`.** A `try` with only `finally` keeps the types
    apart, so the handlers around it see each one, and each converts by
    itself to the function's type (`fl_finally*`). A `with` whose body raises
    several types passes on the *one* type of rule 8, so handlers for each
    of two types around it do not take it (`wi_typed`; below).

### Elsewhere

14. **Function types.** `def() raises EA -> Int` takes a function that
    raises exactly `EA`, or has no `raises` (`ft_*`, `fy_to_*`). There is no
    conversion of the error, and `raises Never` is a type like any other: such a
    function fits only `raises Never` (`fy_to_*_fn`). In the same way a
    struct's method implements a trait's if it has the same error type or no
    `raises` (`tr_*`). Generic code that calls a method with
    `raises Self.Er` may let the error out only where it `raises X.Er`
    (`fy_tr_generic_*`).

    A parameter `[Q: AnyType]` with `def() raises Q` finds the type, and
    `Never` for a function that does not raise (`pa_*`, `fy_gen_*`). With two
    such arguments the first decides (`fy_gen_two*`). The same holds where the
    function type is the bound of another parameter, `[Q: AnyType, G: def(Int)
    raises Q -> Int](g: G)`, or stands in `Some[…]`, and for its other types
    too (`fy_gent_*`, `fb_*`). The generic code sees the errors that the bound
    names, also for a function that raises none (`fb_g_*`, `fb_q_*`). A parameter declared `g: def(Int) raises EA ->
    Int`, with neither `thin` nor `Some`, can be given no function
    (`fy_to_c_*`, `fy_genc_*`). Two functions that differ only in
    `raises` are one signature (`ov_err*`).

15. **Methods** of all kinds raise typed errors: `__init__`, `__getitem__`,
    operators (`me_init`). A destructor must not raise. In a nested function
    the error type comes before the captures (`nf_local*`).

16. **The library's errors** (`li_*`, `le_*`). `d["b"]` and `d.pop("b")` of a `Dict` or a
    `StringDict` raise `DictKeyError[K]`, `d.popitem()` `EmptyDictError`, `next(it)`
    `StopIteration`, `o[]` of an `Optional` `EmptyOptionalError[T]`, and files `IOError`
    ([input](../input/README.md)). `Int("x")`, `Float64("x")`, `xs.index`, and the methods of `Set`, `Counter`,
    `Deque` and `LinkedList` raise `Error`, `s.remove(x)` with the text
    `DictKeyError[…]()`. All convert to `Error`.
    - A program imports `DictKeyError` and `EmptyDictError` from `std.collections.dict` and
      `EmptyOptionalError` from `std.collections.optional`, not from `std.collections`.
      Without the import a handler with no type still gets one as `e`.
    - Each is made with `()`, is written and shown by `repr` as its name with `()`, and
      copies implicitly. None has `==`, a hash or a field (`le_dk_eq`, `le_hashit`). The
      argument may be left out where it is known (`le_make_noarg_type`): nowhere else,
      so `DictKeyError()` alone and `except DictKeyError as e` are rejected (`oe_*`).
      Without its import such a name, like `Set()` or `Deque()`, is not declared at all,
      and that is then the error (`nb_*`).
    - Two different ones in a `try` have the common type `Error` (`le_two_types`).

17. **When the program is compiled** a function that raises can be called
    inside one that handles the error (`ct_caught`), but not in the value of a
    `comptime`, even in a `try`.

18. **Order of the type errors of a `try`:** its body, no common type, its
    handlers, the types that no handler takes, and then its `else` (`or_*`).

## Classes of the rejections

| Program | Compiler's message | Class |
| --- | --- | --- |
| rule 7, a type that no handler takes, or a `with` that raises two (rule 13); `except Writable as e` | unhandled error types in try body: 'EB', 'EN' | `unhandledError` |
| rule 8, no common type, also when one `raise` comes after another or in an empty loop | cannot find a unified error type for the try body: EA, EN | `noCommonError` |
| `raise EA(1)` or a call that raises, with `raises Never`; `raise 3` with `raises Writable` | cannot implicitly convert 'EA' value to 'Never' in raised value | `typeMismatch` |
| `raise EA` | cannot implicitly convert 'EA' type as a value to an instance of 'EA' | none yet, as wherever a type stands for a value ([names-values](../names-values/README.md)) |
| `main() raises EA`, `main() raises Never` | 'main()' can only raise 'Error'; remove the explicit error type | `noMain` |
| `comptime a = ra(1)` | cannot call raising function in comptime initializer | as [comptime](../comptime/README.md) |
| `raise .bad` in the body of a `try`, whatever its handlers are; outside one `.bad` is looked up in the type that the function raises | cannot resolve inferred member without a contextual type | `caseWithoutType` |
| `raise {}`, `raise {x=1}` or `raise []` in the body of a `try` | cannot emit initializer list without a contextual type | `invalidType` |

`raises EA, EB`, `-> Int raises EA`, `raises ref EA`, `except EA e:` and
captures before the error type are syntax errors. So is all that is not a
name before `:` without `as`: `except GE[Int]:`, `except (e):`, `except ():`
or `except 3:`, with a message about `for` loops (`tests/parse/`,
`syntax_prose_eh_*`).

## Two differences from the documentation

- The [manual](https://mojolang.org/docs/manual/errors/) calls a function
  with `raises Never` the same as one that does not raise. A value of the
  first does not convert to the type of the second (`ft_never`). Draft:
  `docs/conformance/compiler-bugs/issue-1918-raises-never.json`.
- It says that a handler that cannot be reached gives a warning. It does, but
  if the handler uses `e` the program is rejected (`th_unreach`; rule 9).
  This is a compiler bug that is reported already and open,
  modular/modular#7812, so it has no draft here. The probes are recorded with
  what the pin does, and change when it is fixed.

## Probe families

`ty_` which types, `ra_` what is raised, `pr_` passing on and `main`, `lf_`
lives and moves, `mg_` and `mo_` the common type, `th_` typed handlers, `ud_`
and `dh_` dead handlers and code, `di_` loops in them, `dr_`, `ds_` and `dt_` leaving a function from one, `mv_` moves, `lx_` conversions on the way out,
`rt_` types after `raises`, errors of the text that the program does not raise, `or_` order of the errors of a `try`, `nt_` one `try` in another, `in_` the first
value of a variable, `nv_` `Never`, `pa_` generic, `ft_` function types,
`fy_` and
`fb_` more function types, `tr_` traits, `me_` methods, `na_` and `im_` names in `except`, `fl_` flow, bare
`raise` and `finally`, `ne_` and `nf_` a `try` with no handler, `bm_` `e` given away before a bare `raise`, `wi_`
`with`, `li_` and `le_` the library, `ct_` compile time, `en_` enums, `oe_` types with an open parameter, `open*` a raised value with no type of its own, `ch_` order of
the errors, `un_` errors not used, `random_` and `random2_` generated programs.

## Status

Done but for the probes of [behind.json](behind.json). The model gives the
compiler's result on 1,097 of 1,100 random programs of typed errors, and the
design is in
[semantics-typed-errors.md](../../../docs/decisions/semantics-typed-errors.md).

Left: a call where a type stands, as after `raises` (`ty_call`), which is a part of
[syntax](../syntax/README.md), the choice of an overload for braces that an
`Error` takes too (`eb_08`, `eb_09`, `eb_10`, `eb_38`, #1917), and the
class of four rejections (`wt_genc`, `r_typ_cond`, `ec_len`, `er_len`).
