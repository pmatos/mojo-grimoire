# Feature: the with statement

A feature of the rule loop (#1821)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder covers `with`: what it calls on a context manager, what its name
holds, what dies when, and what an `__exit__` for errors does. It needs no
input. [input](../input/README.md) has the other half of the feature, how a
program reads a file, standard input and its arguments.
The feature combines with settled rules: deaths
([destruction](../destruction/README.md), #1592), copies and moves
([transfers](../transfers/README.md), #1594), errors
([raising](../raising/README.md), #1593) and calls that wait for an operand
([operand-order](../operand-order/README.md), #1582).

## Rule

This rule explains the recorded result of every probe in this folder (steps
1 to 3 of the loop). The first hypothesis was Python's: enter, run the body,
exit. The probes kept that and added two things: a manager with no
`__exit__` hands its work to the value that it returns (point 3), and an
`__exit__` for errors is chosen before the type of the error is known
(point 6).

1. **The statement.** `with M as x: body` evaluates `M`, sets `x` to
   `M.__enter__()`, runs the body, and calls `M.__exit__()` on **every** way
   out of the block: its end (`basic`), a `return`, after its value is
   evaluated (`ret`), `break` and `continue` (`brk`), and an error
   (`raise_try`).
   - When `M` is not a place, its value is kept in a hidden variable, and
     dies after `__exit__` (`basic`, `ep_call`).
   - When `M` is a place, it is used **where it is**. Its subscript is
     evaluated once (`m_index_changes`, `m_index_call`), and `__exit__` sees
     what the body did to it: after `c = C(2)` in the body it is 2 that
     exits (`ep_place_later`, `ep_elem_change`, `ep_place_mut`, `m_ref_change`).
     It dies after its last use, which may be that `__exit__`
     (`place_last`, `place`). A body that moves it away must put a value
     back (`mgr_moved_in`, `mgr_moved_in_back`); `_ = c^` moves nothing
     (`ep_place_moved_in`).
   - `with A as x, B as y:` is `with A as x:` around `with B as y:`. So `B`
     may use `x` (`second_uses`, `two_dep`), the exits run last to first
     (`two`), and an error in making, entering or leaving `B` is one in the
     body of `A` (`r_enter2`, `r_exit2`, `r_make2_eat`). An `__enter__`
     that raises does not run its own `__exit__` (`r_enter`).
   - `as x` may be left out (`noas`), the body may follow on the line
     (`oneline`), and `M` may be a conditional expression with or without
     parentheses (`m_ternary`, `m_ternary_bare`).
2. **The name** is a new variable of the block, which can be changed
   (`assign_as`). It hides an outer one of any type (`as_existing`,
   `as_existing_str`). It is not known after the block, and nor is a
   variable that the body declares, `unknownVariable` (`scope`, `vis`). The
   body is a scope in that block, so it may declare the name again
   (`redecl`, `body_redeclares`). So may a second manager (`same_twice`).
   - It owns its value: a reference that `__enter__` returns is copied, or
     is `implicitCopy` for a type that cannot be (`refS_*`, `refF_*`).
     `as ref x` holds the reference (`t_ref`, `t_ref_mut`), and is
     `escapingReference` for a value (`as_ref`).
   - `as (a, b)` takes a tuple apart (`t_tuple`), `as _` drops the value
     (`as_under`), `as var x` is `as x` (`as_var`).
   - `as o[i]`, `as h.v` and `as f(o)`, for an `f` that returns a reference,
     assign to that place (`as_member`, `t_field`, `to_call_int`). A literal
     or another value is `immutablePlace` (`t_literal`, `to_value`, `to_sum`).
     In parentheses, a name is a new variable (`to_name_in_parens`).
   - The subscript or the call of such a place is evaluated after
     `__enter__` when the value is passed in registers: numbers, `Bool`, an
     `Optional` or a tuple of them, a struct that is register passable
     (`t_index_order`, `to_index_int`, `_float`, `_optional`, `_small`). Any
     other value is built in its place. So the subscript and the end of the
     old value come first, after the manager is made (`to_index_struct`,
     `_owned`, `_text`, `_list`, `to_call_owned`), as in an assignment.
   - `as x: Int:` has no type in it. The body starts after `x:`, and is the
     statement `Int:`, which is `valueAsType` (`as_typed`).
3. **What dies when** depends on whether the manager's type has an
   `__exit__`.
   - **With one**, the value of `__enter__` dies after its last use, at once
     if the block does not name it (`val`, `val_unused`, `val_noas`), and
     may be moved away (`x_move_exit`, `ret_x`). The manager lives until its
     `__exit__` has run.
   - **Without one**, it is the other way round. The manager dies right
     after `__enter__`, unless the value refers into it (`t_ref_noexit`,
     `refF_no_anon`), and the **value** is kept until the block is left,
     named or not, on every way out (`own`, `own_noas`, `raise_own`,
     `p_brk_noexit`, `rT_no_*`). So it is still in use at the end of the
     block, and moving it away is `uninitializedUse` (`ret_x_noexit`,
     `x_move_noexit`). A new value may be assigned to it
     (`x_reassign_noexit`). This is how a file closes.
4. **The methods** are found and called as any method is.
   - `__enter__(var self)` or `(deinit self)` consumes the manager, and so
     needs a value, `c^`, or a type that can be copied, which is copied
     unless this is its last use (`own`, `place_own`, `place_own_move`,
     `cp_var_last`, `cp_var_later`). A type that has such an `__enter__`
     and any `__exit__` is `consumingManager` (`taken_*`), found once the
     manager has its type. When another overload takes `self`, that one is
     called, and there is no error (`ent_overload`, `taken_either`).
   - `__exit__(var self)` and `(deinit self)` consume it at the end
     (`rInt_v_*`, `rInt_d_*`, `cp_exitvar_later`).
   - `mut self` changes the manager in place, and is `immutablePlace` where
     it cannot be changed (`ep_mut_place`, `ep_readonly_mut`,
     `ep_exitmut_ro`).
   - A type with no `__enter__` is `missingMethod` (`noenter`, `int`,
     `only_exit`). An `__exit__` for errors alone, a method that needs
     more arguments and a static `__exit__()` are `arityMismatch`
     (`rInt_E_named`, `ent_args`, `ent_static`, `xs_plain*`). Parameters with a default
     are fine (`ent_default`).
   - A static `__enter__()` is called with nothing (`xs_enter`), but a static
     `__exit__` gets the manager as an argument. One with a single parameter for it
     works in a function that cannot raise (`xs_self_quiet`), and is
     `arityMismatch` in one that can (`xs_self_raises`).
   - The result of the plain `__exit__` is dropped, whatever it is: `True`
     stops no error (`exit_returns`, `exit_returns_true`).
   - In a generic function the bound's methods count, so an `__exit__` for
     errors that only the type has is not called (`gen_trait_err`,
     `go_trait_*`).
   - A manager may hold a function that captures variables. They are used, and
     so stay alive, until the last method that runs (`wc_*`).
5. **An `__exit__` for errors**, `def __exit__(self, e: Error) -> Bool`, is
   called in place of the plain one when the body raises (`e_reraise`), and
   not on another way out (`e_ok`, `p_ret_E`).
   - Its result is a condition: true **stops** the error, and the program
     goes on after the `with` (`e_eat`), false raises the error again. It
     may be anything that can be a condition (`x_Int_bad`, `x_Int0_bad`,
     `x_Str_bad`, `x_Bool2_bad`), and `missingMethod` otherwise, even if the
     body cannot raise (`x_None_ok`, `x_T_ok`, `try_no_result`). Only in a
     function that cannot raise, outside a `try`, is it not looked at when
     the body cannot raise either (`quiet_*`, `handler_no_result`).
   - An error that it raises itself takes the place of the first
     (`r_exitE`, `x_bad_bad`). So does one of a plain `__exit__`
     (`r_exit_bad`).
   - **The compiler takes for granted that it may stop the error**, so a
     path goes from every call that can raise to the statement after the
     `with`: a function needs a `return` there (`missing_ret_E`,
     `missing_ret_raise_E`), and a variable that the body sets or moves is
     not known to be set there (`init_in_E_bad`, `move_in_E_use`). With a
     plain `__exit__`, or when nothing in the body can raise, there is no
     such path (`missing_ret_raise`, `missing_ret_E2`, `init_in_E`).
   - The function must still be declared `raises`, since false raises
     again (`nr_E`), unless the body cannot raise (`nr_E_nobody`).
6. **Which `__exit__` is the one for errors** is decided before the type of
   the error is known. The compiler looks for one that can be called with a
   single positional argument **of a type that it does not know yet**.
   - One with a concrete type fits, whatever the type is: `Error`, `Int`,
     `String` or a struct (`x_other_*`, `x_str_*`, `x_typed_*`). So does a
     generic one whose bound is `AnyType`, `Movable`, `Copyable`,
     `ImplicitlyCopyable` or `Deinitable` (`x_gen_*`, `x_genC_*`,
     `x_genM_*`, `x_g_IC_*`, `x_g_De_*`). More parameters with a default do
     no harm (`x_dflt2_*`).
   - One does not fit if its bound is any other trait, `Writable`,
     `Equatable` or the program's own (`x_genW_*`, `x_some_*`, `x_g_Eq_*`,
     `x_g_own_*`), if it takes `mut e` (`x_mut_*`), a keyword-only `e`
     (`x_kw_*`) or two arguments (`x_two_*`).
   - **The parameter in brackets is the one type of all errors of the body**,
     as that of `e` in a plain `except` is, and `Error` when nothing in the body
     raises (`go_gen_name`, `go_gen_and`). A parameter whose type only holds
     that parameter, `List[Q]`, does not fit (`go_list_gen`), nor does `mut e: Q`
     (`go_gen_mut`).
   - A static one that takes an error alone fits too, but the call then gives it
     the manager and the error. So where an error is allowed it is
     `noMatchingMethod`, even if the body cannot raise (`xs_ok_try`,
     `x_static_*`), and the errors of the body are made in the type of its second
     parameter, or of its result when it has none, `typeMismatch` if they do not
     convert (`xs_none`, `xs_dflt`). Elsewhere it is not looked at
     (`xs_ok_noraise`). One with a receiver is taken before it
     (`xs_and_concrete`).
   - A concrete one is taken before a generic one (`x_both_*`,
     `x_oopsgen_*`). **Two concrete ones that fit cancel each other**
     (`x_over_*`, `x_over2_*`, `x_errint_*`), and a generic one beside
     them is not taken either (`x_three_*`).
   - When none is left the plain `__exit__` runs on an error too, and
     nothing says that the other is never called. The compiler does warn that
     the code after the `with` cannot be reached.
   - A default for `e` beside a plain `__exit__` is `ambiguousCall`
     (`x_def_*`). Alone it serves both ways out (`x_def_only`).
   - Then each error of the body is made in the parameter's type, or converted
     to it before the call, as a function that raises this type makes them
     (`ty_a_EI_rI`), and is raised again in it. One that does not convert is
     `typeMismatch`: `Error` to `Int`, a struct to `Error` (`x_other_bad`,
     `x_None_boom`, `ty_b_EA_rA`). For a generic one it must meet the bound,
     `noMatchingMethod` otherwise (`x_g_IC_boom`). The parameter's type must be
     one that the function around can raise, even if the body cannot raise,
     unless the function cannot raise at all (`x_typed_ok`, `ty_fn_raisesO`,
     `ty_fn_no`, `ty_in_try`). In a function that `raises`, that is any type
     that converts to `Error`, such as an `Int` or a list (`raises_of_*`). In a
     `try` it is any type (`try_of_plain`).
   - In a function that cannot raise, a body that raises is `raisingCall`,
     whatever type `__exit__` takes (`wo_one_*`, `wo_nest_*`).
   - In a function that raises, or in a `try`, **the body also counts as one
     that raises at each of its other ends**, whether it can raise or not: the
     normal one, a `return`, a `break` and a `continue`. That error is only
     raised again, never stopped. So an `except` around the `with` can be
     reached and has a value for its error (`en_only_e`), and one for
     another type has none (`en_both`). A `return` in the body does not
     save the function from needing one after the `try` (`en_ret`), and what the
     body has set or moved by then is set or moved in the `except`
     (`en_set_*`, `en_move_*`). A value that the `except` reads lives until
     right before the plain `__exit__` then, on each way (`en_live_*`). A body with no such end, a loop without one,
     counts as a handler that no error reaches (`en_loop`).
   - **A `with` that has no `__exit__` for errors gives its errors one type** too,
     that of a plain `except` around the body. So a body that raises `EA` and
     `EB` raises `Error`, which no `except EA` around the `with` takes
     (`wo_two_*`). A `finally` does not do so (`wo_two_finally`).
7. **Which error comes first:** the managers with their `__enter__`s, in
   order, then the body, then the `__exit__`s (`order_err*`).

## Checked on programs that the rule had not seen

A script that applies the rule wrote random programs, with up to three
managers of seven types in nested `with`, `for`, `if` and `try`, and
predicted each program's output. It was right on the last 400 of 400 at the
default level, and on 100 of 100 at `-O0` before them. Two earlier rounds
missed one program each, both by faults of the script and not of the rule.
Twenty of the programs are here (`rand_*`).

## The probes

- `forms_*` and `programs_*`: single forms, by what they try. `ep_*` the
  manager's expression, `as_*` and `t_*` the target, `r_*` errors in the
  manager's own methods, `n_*` nesting, `p_*` ways out of the block, `cp_*`
  managers that can be copied, `ent_*` signatures.
- `matrix_*`: `ENTER_EXIT_USE`. The form of `__enter__` (`rInt` returns an
  `Int`, `rT` a value that shows its death, `refF` a reference to a field,
  `refS` to itself, `vT` takes `var self`, `mT` `mut self`), the form of
  `__exit__` (`no` none, `r`, `m`, `v`, `d` by the convention of `self`,
  `E` for errors only, `rE` both), and `named`, `anon` for no name,
  `place` for a manager in a variable, or `bad` for a body that raises.
- `facts`: managers that `__enter__` consumes (`taken_*`), a body that cannot
  raise, by where it stands (`quiet_*`, `try_*`, `raises_*`), and names.
- `targets`: `to_*`, targets that are no name.
- `errors_*` and `exits_*`: `x_FORM_BODY`. A form of the `__exit__` for errors, and a body
  that cannot raise (`ok`), raises an `Error` (`bad`) or a struct (`boom`).
- `errors_types_*`: `ty_BODY_EXIT_FUNCTION`, what the body raises, the type
  that `__exit__` takes and the type that the function raises, with `EA`, `EB`
  and `EI` for structs, `rA` and `rI` for functions that raise them, `rp` for one that
  cannot raise and `T` for a `try`.
- `errors_ends`: `en_*`, the ends of a body as errors.
- `exits_open_*`: `go_*`, an `__exit__` with parameters in brackets, a default
  or one that raises. `exits_static`: `xs_*`, static ones. `ways_own`: `wo_*`, a
  `with` in a `with` or a `try`, and errors of two types in one body.
- `random_*`: the random programs.

`T`, `C`, `O`, `V`, `E` and the like at the top of each template print when
they are made, entered, left and destroyed.

## Errors with no class yet

These have the class null when recorded, which the probe guard does not
allow, so the probes are left out.

| Error | The compiler's message |
| --- | --- |
| `with` at the top level of a file | 'with' must be contained in a function |

`with (A as x, B as y):` and a comma before the colon are syntax errors.

## Left out: likely compiler bugs

Drafts for #177, in `docs/conformance/compiler-bugs/`:

- `break`, `continue` or `return` out of a `with` whose `__exit__` can raise,
  or a `try` whose `finally` can, inside an outer `try` crashes the compiler
  (`issue-1821-finally-exit-crash.json`).
- `__exit__(self, ref e: Error)` or `(self, *e: Error)` crashes it in a
  function that raises (`issue-1821-exit-ref-crash.json`).
- Two `__exit__` for errors of different types, or a bound of `Writable`,
  are never called (`issue-1821-exit-overload-ignored.json`). The probes
  record what the compiler does; a fix would change the third and
  fourth items of point 6.

## Status

The model runs `with` (#1821). A script wrote 1,800 random programs, and the
model agrees with the rule on 1,780 of them. In the other 20 a value that only
the handler or the cleanup uses dies at another time, which a plain `try`
shows too (#1593). The probes still in `behind.json` need something other
than `with`:

- an `__exit__` that is generic or takes `Some[…]` and that rule 6 takes, with
  `Error` as the type argument (`x_g_IC_*`, `x_g_De_*`, `x_gen_*`, `x_someA_*`);
- static methods (`ent_static`, `x_static_*`) and a trait's method in a generic
  function (`gen_trait_err`);
- when the old value of an outer variable dies that an inner block assigns
  (`ref_*`, `m_ref_change`, `ep_place_later`, `x_reassign_noexit`,
  `dead_after_ret_*`; #1592, #1594);
- an `Optional` stored at a subscript (`to_index_optional`), and the messages for `as x: Int:` and `as a + 1`
  (`as_typed`, `to_sum`).
