# Feature: raising as a path out

A feature of the rule loop (#1593)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.
It combines with the order of an operation's operands
([operand-order](../operand-order/README.md), #1582) and with when a value
is destroyed ([destruction](../destruction/README.md), #1592).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). It replaces the first hypothesis, which
destroyed every live value at the edge newest first: the probes showed
that the raising operation's own values go first, that parameters go
before locals, and where an edge leaves inside an operation.

An operation *can raise* when it is a `raise` statement or a call of a
function, method, operator, getter, setter or `__init__` declared
`raises`.

1. **The error edge.** Each operation that can raise and that can be
   reached has two ways out: its normal end, and an *error edge* to the
   innermost enclosing `except`, else to the `finally` of the innermost
   `try` that has one, else out of the function, to the same edge of the
   call in the caller (`c_frames_*`), or, out of `main`, out of the
   program, which fails (`a_main_*`). After an `except` that falls
   through, the error path rejoins the normal one after the `try`; a
   `finally` reached by the edge runs and then sends the error on
   (`f_finally_*`, `f_only_fall`). An `else` is on the normal path only
   (`f_else_*`, `d_else_init`). A `raise` inside a handler takes the
   edge of the next enclosing `try` (`f_nested_raise`, `d_handler_raises`).
   Nothing else in a `try` body leads to its handler.

2. **A handler no edge reaches is dead code.** A `try` body with no
   operation that can raise, or whose every raise is caught by an inner
   handler that cannot raise, never reaches its handler: no value is kept
   alive for it, and its reads are not checked (`e_none_*`, `e_quiet_*`,
   `e_caught_*`, `i1570_1`, `i1570_2`). An operation under `if False` is
   not reached (`e_false_*`); any other condition counts, whatever its
   value when the program runs (`e_cond_*`, `e_while_*`), and so does a
   call declared `raises` that does not raise when it runs (`e_maybe0_*`).
   Code after an unconditional `raise` is dead too: a value used only
   there dies at its last use before it (`a_S_*`).

3. **Where in an operation the edge leaves.** The edge leaves at the step
   of the operand-order rule in which the raising call runs: a nested call
   in step 1, a late getter in step 2, after the copies of the operands
   before it (`g_get_after_copy`, `g_get_before_copy`), the operation
   itself in step 5, after its moves and copies (`b_callee_*`,
   `d_move_into_raising`). What came before that step is done and what
   comes after is not: a value moved in step 4 is still in place when a
   nested call raised in step 1 (`d_move_arg_then_raise`,
   `d_raise_then_move_arg`, `g_get_after_move`), and the target of an
   assignment whose value raised keeps its old value
   (`g_assign_target_kept`, `i1542`). A call declared `raises` does not
   build the assigned value in place: the old value dies when the new one
   is stored, after the call, as when the call raises it stays
   (`g_assign_raising_kept`).

4. **The flow checks follow the edge.** The edge carries the state of
   every variable at the step where it leaves. A variable assigned before
   the raising operation is initialized in the handler, one assigned after
   it is not (`d_IB_*`, `d_IA_*`); a value moved before it is gone, one
   moved after it is not (`d_MB_*`, `d_MA_C_H`, `d_two_raises`, `i1462`).
   Where the paths meet after the `try`, a value must be initialized on
   each of them, the normal path and every handler that falls through
   (`d_*_T`, `d_handler_refills`, `d_handler_returns`,
   `d_else_init_handler`). An edge out of a function needs every `mut`
   parameter initialized, and a use of a moved one is `uninitializedUse`
   at the raising operation (`c_mut_*`).

5. **Destruction on the edge.** A value dies right after the last step
   that uses it on each path, and the error edge is one more path. So a
   value that the normal path still needs but the error path does not
   dies on the edge, before the handler, the `finally` or the caller sees
   the error. One the error path uses, in the handler, the `finally` or
   after the `try`, lives to its last use there (`a_scope_*`, `f_*`,
   `e_finally_L`, `i1477`). Where a `raise` statement stands under a
   condition, the values its branch no longer uses die where the paths
   split, at the start of the branch (`a_K_*`, `c_init_*`). On the edge
   they die in this order:
   1. **The raising call's own frame**, if the call ran: its parameters,
      newest first, then its locals, newest first (`c_params_*`,
      `c_conv_*`, `g_ctor_args`). `mut` and borrowed parameters belong to
      the caller and stay. In an `__init__`, `self` counts as a parameter:
      the fields assigned so far die one by one, in the order the struct
      declares them, whatever the order they were assigned in
      (`c_init_*`); once every field is assigned, `self` is whole and its
      destructor runs (`c_initdel_*`).
   2. **What the call's normal end destroys**, if the call ran, in the
      order in which its normal end destroys it: the temporaries it
      borrowed and the operands whose last use it is (`b_callee_*` against
      `b_normal_*`; `b_callee_DL` against `b_arg_DL`; `a_last_call`,
      `c_dying_local`, `b_nest_dying`, `g_temp_receiver`). Where the call
      never ran, because the edge left in step 1 or 2, an operand whose
      last use it would have been is like any other value.
   3. **The parameters** of the function where the operation stands,
      newest first (`c_params_*`, `c_temp_param`).
   4. **Every other value, newest first**: the temporaries of the statement
      made so far, such as the results of earlier nested calls, copies
      loaded in step 2 and the elements of a literal being built, which
      are newer than any local (`b_arg_*`, `b_nest_live`, `g_literal_*`,
      `i1489`), then the locals, newest first by where they are declared,
      whatever the order in which they were initialized, assigned again
      or would be used (`a_*`, `a_init_*`, `a_reassign_*`, `i1571`). A
      literal already built dies as a whole, its elements in order
      (`g_literal_nested`).

   This is the destruction rule seen from the edge
   ([destruction](../destruction/README.md), rules 2 and 3): the raising
   call's own values were last used by the call, an earlier step than the
   edge, so they die first; steps 3 and 4 are the order of several deaths
   at one point, which holds on the normal path too (`b_normal_*`). The
   probes here add that a variable counts as made where it is declared,
   not where it gets its first or a later value (`a_init_*`,
   `a_reassign_*`).

## Probes

Each program prints what it does, so the order of its lines shows when
each value dies and where the error goes. `W(n)` prints `del n` when it
dies; `bad()` prints `raise` and raises.

- `a_SRC_PERM`: locals `q`(1), `b`(2), `m`(3) declared in that order in a
  `try`, a raising operation, then the three used in the order `PERM`.
  `SRC`: `C` a call that returns a value, `V` one that returns none, `M` a
  method of `b`, `G` a late getter, `O` `b + m` with a raising `__add__`,
  `I` a raising `__init__`, `L` an element of a literal, `F` a call two
  frames deep, `S` an unconditional `raise`, `K` a `raise` under `if`.
  `a_out_*` raise out of a function with no `try`, `a_main_*` out of
  `main`. `a_init_PERM` declares the three uninitialized and assigns them
  in the order `PERM`; `a_reassign_V` assigns `V` again; `a_scope_*`
  declares two of four locals before the `try` and uses the named ones
  after it; `a_last_*` uses `b` last before, by or after the raising call.
- `b_AT_XY`: `f(X, Y, k)` beside a local `o` that lives on. `AT`: `arg`,
  where `k` is `bad()` and raises in step 1; `callee`, where `f` raises
  once it runs; `normal`, where nothing raises. Kinds: `R` a temporary
  borrowed, `T` a temporary into a `var` parameter, `D` a local borrowed
  for the last time, `L` a local borrowed and used later, `C` a local
  copied into a `var` parameter and used later, `M` a local moved in.
  `b_nest_*` raise in `f_r(a)` inside `h(T(5), f_r(a))`.
- `c_params_PERM`, `c_conv_*`, `c_frames_*`, `c_dying_*` and
  `c_temp_param`: parameters, `self` and locals of a function the error
  leaves. `c_init_PERM_K`: an `__init__` that assigns its fields `a`, `b`,
  `c` in the order `PERM` and raises after `K` of them; `c_initdel_*` the
  same with a destructor. `c_mut_*`: a `mut` parameter moved out, and
  given a value again or not before the error leaves.
- `d_AP_S_U`: a variable initialized (`I`) or moved (`M`) before (`B`) or
  after (`A`) a `raise` (`S`) or a raising call (`C`), then used in the
  handler (`H`), after the `try` (`T`) or in a `finally` (`F`). The other
  `d_*` probes move into a raising call, beside a raising argument, and
  give values again in handlers, `else` and nested `try`s.
- `e_BODY_H`: a `try` body that may or may not reach its handler, whose
  handler reads a live value (`L`) or an uninitialized one (`U`).
- `f_SHAPE_END`: values used in the handler, in `else` or `finally` and
  after the `try`, with a handler that falls through, raises again or
  returns. `f_loop_*` catch in a loop and `continue`, `break` or fall
  through; `f_nested_*` nest two `try`s.
- `g_*`: raising getters, setters, operators, constructors, literal
  elements, conditions and assignments inside the steps of an operation.

The `iNNNN` programs are the examples of the folded issues.

## Disagreements with the model

This folder's own `behind.json` lists every probe of it that the model
gets wrong.
When they were recorded, the model agreed with 76 of the 309 new probes
and with none of the folded ones. In outline, the model:

- destroyed the values on an edge oldest first (fixed in step 4: the
  parameters, then the locals, each newest first), and left out the
  raising call's own values: its temporaries, the values that die at it
  and those that die right after its statement, and the elements of a
  literal or the arguments of a fieldwise construction built before one
  that raises (all fixed in step 4);
- kept a value declared before the `try` alive past the handler when
  only the normal path uses it again, and destroyed what a conditional
  `raise` leaves behind at the `raise`, not where the paths split (fixed
  in step 4: a `raise` goes where its error goes, out of the function or
  to the handler, so what neither path reads dies where the paths split);
  with a `finally`, a value that neither the handler nor the cleanup
  reads lived until the cleanup ended (fixed in step 4: when the error
  goes on after the cleanup, it dies before the cleanup starts);
- did not carry the flow checks along the edge: it accepted a handler or
  a `finally` that reads a value moved before the raise, and then got
  stuck when it ran, and it did not reject a `mut` parameter left moved
  out by an error (fixed in step 4);
- checked a handler that no edge reaches, and kept the values that only
  such a handler uses alive through the body (both fixed in step 4: a
  handler that no error reaches, and a branch that a literal condition
  rules out, keep nothing alive);
- did not destroy the fields of a `self` whose `__init__` raised (fixed
  in step 4: they die in the order of the fields before the error
  leaves);
- did not read a method of a call's result (`g_temp_receiver`,
  `c_conv_self_var`; fixed for #1599).

After step 4 the model agrees with every probe here but
`try_hidden_temp_order` and those found on 2026-12-22 (see below).

## Folded issues

- #1462, Track moved values and mutable parameters across raises and handlers: `i1462`
- #1477, Retain a struct for the next iteration after a caught exception: `i1477`
- #1489, Destroy an earlier argument temporary when a later argument raises: `i1489`
- #1542, Keep a struct whole when the value assigned to one of its elements raises: `i1542`
- #1570, Ignore a handler whose try body cannot raise: `i1570_1`, `i1570_2`
- #1571, Destroy locals in reverse order when a call's error leaves the function: `i1571`
- #1575, Destroy a value where the paths of a try body to its handler part: `i1575`

`i1575` was held until the ends of values followed the statements that raise.
`i1477` was held while the flow checks followed the error edge and the
liveness did not: the body's elaboration destroyed `t` on the path to the
`raise`, which the handler's path still needs.

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.

## Disagreements found later

- `callee_temp_arg`: a temporary argument of a call is destroyed when
  the callee raises, before the handler runs. Found in the review of the
  late getters passed `mut` (#1582).
- `try_invalidated_in_except` and `try_getter_invalidated_in_except`: a
  reference that an append or a late getter invalidates in a `try` body,
  before the body raises, is invalidated in the handler too. The model
  accepts its use there. Found in the review of the late getters that
  invalidate references (#1582).
- `try_nested_call_arg_leak` and `try_lit_index_arg_leak`: an argument
  that is evaluated before a nested call or a literal index, and is then
  raised past, is destroyed before the handler runs. The model did not
  destroy it. Found in the same review, and fixed there with `i1489`.
- `try_index_temp_leak`: `two(e[0], a[C(3)])`, where the getter of `e`
  raises. The compiler destroys `C(3)`, made in the index of `a`, before
  the handler runs. Fixed in step 4: a getter that never ran gives up
  what its index made.
- `g_assign_raising_kept`: an element assigned the result of a call
  declared `raises`, which returns or raises. Its old value dies after
  the call, where a call that cannot raise builds its result in place and
  destroys the old value first. Found in step 4 with `i1542`, fixed there.
- `try_hidden_temp_order` and `raise_var_param_first`: the arguments of
  a call already evaluated when a later one raises die last first, and
  after a `var` parameter's temporary. `raise_var_param_first` is fixed
  in step 4 (the parameters die before the statement's temporaries); the
  model still destroys a hidden temporary declared for the statement
  with the locals, after the arguments made before it
  (`try_hidden_temp_order`).
- `g_method_temp`: a method that raises, given a temporary, `x.r(T(4))`.
  The compiler destroys the temporary after the method's own values, as
  for a function. Found while modelling [Optional](../optional/README.md)
  (#1332), and fixed there: the model never destroyed it.
- Found on 2026-12-22 by rewriting the probes at random; the model is
  behind on `raise_destructor_calls`:
  - `try_declared_outside`: a variable declared before a `try` and set in
    its body dies on the way to the handler. Fixed with the
    [ends around a statement that may raise](../raised-ends/README.md)
    (#1593), as those below that say so.
  - `try_handler_value_loop`: a value that only the handler reads dies
    after the last call that can raise, also when a loop follows that call
    in the body. Fixed.
  - `try_raise_in_loop`: a value read after a loop dies at the start of a
    branch in the loop that always raises. Fixed with the ways through a
    [`finally`](../finally/README.md) (#1460).
  - `raise_destructor_calls`: a `var` parameter dies before a temporary
    when a later argument raises, as in `raise_var_param_first`. The model
    has the other order when `__deinit__` calls a function.
- Found on 2026-12-22 by generated programs (#1793):
  - `try_set_outside`: a variable from outside a `try` that its body
    assigns whole, and the handler again. The value from the body dies on
    the way to the handler, as in `try_declared_outside`. Fixed.
  - `a_S_handler_assigns`: a `try` body ends with a `raise` that always
    runs, and the handler assigns a variable that nothing read before. Its
    old value dies at once, since no path needs it. Fixed.
  - `try_assign_after_raise`: a `try` body reads a part of a variable in a
    call that may raise, then assigns the variable whole, and the code
    after the `try` reads it. When the call raises, the variable keeps its
    old value. Fixed.
  - `try_else_assign`: only the `else` assigns a variable, and what
    follows reads it. The old value dies before the `try`, since nothing
    reads it. Fixed.
  - `try_part_assign`: the same for a field that is a struct, which dies at
    the `raise` of an inner `try`. Fixed.
  - `try_kept_for_handler`: a value that only the handler uses dies as soon
    as the last call that may raise has returned, not at the end of that
    call's statement. Fixed.
  - `try_else_after_inner`: a value that only the handler uses, after a
    body that holds another `try` with `except e:`. It dies before the
    statement. Fixed.
  - `try_else_last_use`: a value that the `else` reads for the last time,
    and the handler reads too. It dies at that read (#1866). Fixed.
  - `a_unread_result`: a value with a destructor that a call which may
    raise gives to a variable or a field, and that is never read. When the
    call raises, nothing was stored, and nothing dies there. Fixed.
  - `g_print_temp_raises`: `print(W(1), f())`, where `f` raises. The first
    argument, a temporary, dies then; the model never destroys it.
  - `g_mut_assign`: a function assigns its `mut` parameter whole
    after a call that may raise. When the call raises, the parameter keeps
    its old value. Fixed as `try_assign_after_raise`.
  - `f_moved_then_raise`: a `try` body moves a variable under an `if` and
    then raises there, a `finally` runs on the way, and the code after the
    `try` uses the variable. Fixed with the ways through a `finally` (#1460).
  - `f_finally_assign` and `f_finally_part_assign`: a `finally` assigns a
    variable, or a field of one, that the `try` body read last. The
    elaborated program was rejected as `uninitializedUse`. Fixed with the
    ways through a `finally` (#1460).

## Stack traces

`e.get_stack_trace()` is an `Optional[String]`. It is `None` unless a variable
of the environment turns traces on when the error is raised (`stack*`,
`st_*`), so the model always gives `None`. An `Error` has no field of that kind
(`st_field`). `StackTrace.collect_if_enabled(depth=0)`, which a file imports from
`std.builtin.error`, is an `Optional[StackTrace]` and as empty (`sx_*`).

## Programs left out

A `try` with a `finally`, inside the `finally` of another, crashes the
compiler when both bodies may raise. The draft report is
[issue-1593-nested-finally.json](../../../docs/conformance/compiler-bugs/issue-1593-nested-finally.json).
A `try` after a loop that always raises crashes it too, when optimized
([issue-1593-raising-loop-crash.json](../../../docs/conformance/compiler-bugs/issue-1593-raising-loop-crash.json)).
