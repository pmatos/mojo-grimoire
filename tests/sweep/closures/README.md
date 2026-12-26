# Feature: closures and nested functions

A feature of the rule loop (#937)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers a `def` inside a function, a `lambda`, and above all what a
closure does with the variables it captures: by copy, by move or by
reference. This folder holds captures, uses and lifetimes, the points 3 to
8 below. [closures-types](../closures-types/README.md) holds the forms,
the names, the types and the order of errors, the points 1, 2, 9, 10
and 11. The feature combines with settled rules: copies and moves
([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), the steps of an
operation ([operand-order](../operand-order/README.md), #1582) and raising
([raising](../raising/README.md), #1593).

## Rule

This rule explains the recorded result of every probe in the two folders
(steps 1 to 3 of the loop). The hypothesis was that a closure is a struct
with one field for each captured variable, made where its `def` is
written. The probes kept that, and add how the fields are filled, what
the references keep alive, and that a call passes each variable it refers
to.

1. **Two kinds of nested `def`.** With no capture list, or with `{}`, it
   is a plain function, which cannot use a local variable of the function
   around it. With a capture list, even one that captures nothing, it is
   a **closure**: a value, held in a variable of the `def`'s name.
2. **The capture list** names variables with a convention, and may give
   one default for the others that the body uses. `imm x`, or `x` alone,
   and `mut x` refer to the variable; `ref x` is `mut x` when `x` can be
   changed here and `imm x` when not; `var x` copies it; `var x^`, or `x^`
   alone, moves it. A parameter passed by value, such as `x: Int` with no word
   before it, is no variable in memory: `ref x` and `mut x` of it are
   `immutablePlace`, by a default too, and `imm x` holds its value. An inner closure
   that captures what an outer one holds so follows the same rule. It is a
   question of the type that is written: `x: T` of a type parameter `T` is a place
   unless `T` is `TrivialRegisterPassable` (`bv_*`).
3. **The value.** A closure has one field for each captured variable: the
   listed ones first, in the order of the list, used or not
   (`ca_listed_unused`, `ca_imm_unused`), then those the default captures,
   in the order of their first use in the body, wherever the default
   stands in the list (`mk_default_then_listed`, `mk_listed_then_default`,
   `mk_order_of_use`, `df_1` to `df_5`). A default captures only what the
   body uses, a use inside an inner closure or in code that does not run
   included (`df_unused`, `df_6`, `df_7`, `df_9`, `df_12`). The fields die
   in their order (`mk_order_of_list`, `mk_two`).
4. **Making it** happens when the `def` is reached, each time
   (`us_x21`, `us_loop_copy`):
   - Each `var x`, in order, is passed as to a `var` parameter, by the
     transfers rule: the variable itself when this is its last use, else a
     copy. A type that cannot be copied so is `implicitCopy`, last use or
     not (`mk_nocopy`, `df_29`).
   - Then each field is made, in order: for `var x` by a **copy** of what
     was passed, and for `var x^` by a **move** of the variable, which
     runs its move initializer once. So `var x` copies once at the last
     use of `x`, and twice before it (`mk_copy_last_use`,
     `mk_copy_used_later`, `mk_default_copy`, `mk_move`,
     `mk_move_and_copy`).
   - Then what was passed dies, the last first (`mk_copy_t`,
     `us_y24`, `us_y25`).
   - A closure that is never used is made all the same, and dies at once,
     before what was passed (`mk_never_called*`).
   - Every captured variable must have a value here, one captured by
     `mut` that the body only sets included, or it is `uninitializedUse`
     (`ini_uninit*`, `ini_mut_uninit`, `ini_moved*`, `ini_late`). One that
     the default does not capture need not (`ini_default_unused`).
     `var x^` leaves `x` without a value, and it can be set again
     (`mk_moved_then_set`, `mk_default_move_used`, `ini_cap_move_*`).
5. **References keep the variable alive.** A captured reference is to the
   variable, not to its value now: the body sees later changes, and the
   function sees the body's (`us_change_seen`, `us_mut_seen`, `us_ref_seen`,
   `us_assigned_while_captured`, `va_*`). Any use of the closure, a call, a
   copy, passing it, or its capture by another, is a use of each variable it
   refers to, directly or through a closure it captures. So such a variable
   dies after the last use of the closure, with the others used there
   (`us_y13`, `dt_read_after`, `ne_*`), and moving it away before is
   `uninitializedUse` at the later use (`us_moved_while_captured`, `us_x17`,
   `va_*_move*` but for `va_var_*`). A bare use given to an owner copies as
   long as the closure is used later (`us_x15`, `us_x16`). A variable
   captured by `var` is not used by the closure's later uses, and may die,
   move or change on its own (`us_x18`, `us_y25`, `va_var_*`).
6. **A call passes the variables.** `f(a)` behaves as a call of a function
   with one more argument for each variable that `f` refers to, a read one
   for `imm` and a `mut` one for `mut`:
   - Exclusivity holds between them and the arguments written. The same
     variable, or a part of it, given to a `mut` parameter while `f`
     captures it, or read by reference while `f` captures it `mut`, is
     `argumentExclusivity`; two reads are fine. A closure that captured the
     variable by `var` has its own (`ax_T_*`, `ax_M_*`, `ax_field_*`,
     `ax_mut_closure_self`), and all this holds in the body of another
     closure too (`r_69`). An `Int` given to a read parameter is a value and
     conflicts with nothing (`ax_I_*`, `ax_field_mut_int`). A `var`
     parameter gets a copy, which is made first (`us_y6`, `us_y8`), while
     giving it `x^` conflicts (`ax_mv_*`, `ax_move_while_captured`).
   - Two closures passed to one call conflict in the same way: both `mut`,
     or one `mut` and one `imm`, on one variable, the same closure twice
     included (`ax_two_*`, `us_x2` to `us_x4`). A closure that captures
     two closures does not (`ax_nested_two*`).
   - A call of a closure that captures a list by `mut` may change it, so a
     reference to an element, made before, is invalid after it:
     `invalidatedReference`. So it is through a copy of the closure, another
     closure, a parameter or a field that holds it (`iv_*`). Such a
     reference captured by a closure is used by each use of it
     (`iv_elem_captured*`).
   - The result may be stored in the captured variable, or in a part of it
     (`ax_result_*`, `us_x13`, `us_x14`).
   - The variables are read when the body runs, so in `x.n + f()` the
     order of operands decides, as for any call with an effect
     (`us_reads_late`, `us_order_of_operands`).
   - A closure that raises needs a handler as any call does, and its
     captures keep to the raising rule (`rai_*`, `us_x23`, `us_x24`).
     An error in the body belongs to the body (`rai_body_nohandler`).
7. **In the body**, a variable captured `imm` is a place that can only be
   read: changing it is `immutablePlace` (`bo_imm_*`, `bo_default_imm_*`,
   `ca_imm_assign`). One captured `mut` is a place that can be changed,
   through a reference too (`bo_mut_assign`, `bo_ref_ref`), and one captured
   `var` is a part of the closure, which outlives the call. None is the
   body's own: a bare use given to an owner always copies, at each call
   (`bo_var_copy*`, `bo_var_copied_each_call`, `bo_imm_copy*`, `us_x26`),
   and `^` cannot take it away (`bo_*_move_out`, `us_x27`). The result may
   be a reference to a variable captured `mut` or `ref`, whatever its type
   (`rr_*`, `rf_*`, `ru_*`). `-> ref[x] T` names the variable of the function
   around the closure:
   - Through it the variable can be read, changed and bound by `ref`, as through
     the result of any call (`rf_*_mut_*`, `rf_*_ref_*`). One that the list names
     by `imm` cannot be changed (`rf_*_imm_store`).
   - A closure whose default is `imm`, or that does not capture `x`, has no
     such variable to return. Only a parameter that cannot be changed anyway, passed
     by `read` or `ref`, can be returned by such a default (`rd_def_*`). Returning `x` is then an error, `notCaptured` when it is
     not captured, and returning anything else is `escapingReference`
     (`rf_*_imm_dflt`, `ru_uncap`, `ru_other`, `ru_const`). So it is in a plain
     nested function (`ru_none`).
   - A closure that is declared `raises`, with any type of errors and `Never` too,
     cannot return a reference (`typeMismatch`), used or not. The error follows
     those of its body. A function that captures nothing can, but not where it is given for a
     function type as a trait, `[G: def(mut s: S) raises E -> ref[s.n] Int](g: G)`
     (`closures-types/ra_*`).
   - The expression of a `lambda` is a value, so its result is no reference:
     `typeMismatch` (`rl_*`).
8. **The closure as a value** follows the settled rules for a struct with
   those fields:
   - `var g = f` copies each field when `f` is used later, and hands `f`
     over at its last use (`cc_copy*`, `us_y17`, `df_13`). `f^` moves each
     field (`cc_move*`). A copy of a reference refers to the same variable
     (`cc_imm_copy`, `cc_mut_copy`, `cc_ref_copy`).
   - It can be copied implicitly when each of its `var` fields can, else
     a copy is `implicitCopy` (`cc_nocopy*`, `dt_copy_f_M`). It has no
     `copy` method, `notCopyable` (`cc_dot_copy*`, `cy_no_method`). When each
     field is `Copyable`, a function that takes it with that bound can copy it
     all the same, and so can a list of it (`cy_*`).
   - It can be put in a list, a tuple, an `Optional`, a struct
     (`st_*`, `oc_*`), and captured, by any convention, by another closure
     (`ne_*`). A closure of references that is copied into another still
     refers to the variables.
   - A field captured by `var` can be named from outside, `f.x`
     (`bo_field_from_outside`). For a reference it gives the reference
     itself, a value of the type `ref[x] T`, which is none of `T`: it can be
     bound, copied and put in a list, and has no member, no operator and no
     conversion (`bo_field_of_ref`, `outf_*` in the other folder).
   - It is **trivial** when all the variables it captures, by whatever
     convention, are of trivial types (`Int`, `Bool`, `Float64`, plain
     functions, a struct declared `TrivialRegisterPassable`, or a trivial
     closure), or when it captures nothing. `f^` does not end a trivial
     one, as for an `Int`. A reference to a `T` or a `String` is enough to
     make it not trivial (`dt_mv_f_*`, and `vm_*`, `vt_*_used_after_move`
     in the other folder).
   - `_ = f^` is a use of `f`, and does not end it, as with any variable
     (`dt_disc_*`, `dt_discard`; a point for the transfers rule).
9. **The forms and the scope of the name**, 10. **the types** and 11.
   **the order of errors** are in
   [closures-types](../closures-types/README.md).

## Left out

Programs that meet a likely compiler bug are not recorded. Each has a
record with a draft report, listed on #177:

- A body that changes a variable captured by `var`
  ([record](../../../docs/conformance/compiler-bugs/issue-937-changed-capture.json)).
  Called twice, such a closure can read memory it has freed, and its
  result differs between optimization levels. Whether the change should
  last to the next call or be rejected, as it is in a struct whose
  `__call__(self)` changes a field, is for Modular
  to say: ruled on 2026-12-22 to leave it open until then.
- A closure that returns a reference to its own `var` capture, as `ref[x]`
  ([record](../../../docs/conformance/compiler-bugs/issue-937-reference-to-capture.json)):
  accepted, though the closure dies first.
- A result that is a reference to a `ref` parameter or to an `imm` capture
  ([record](../../../docs/conformance/compiler-bugs/issue-937-reference-result.json)):
  an internal error.
- A closure that copies `x` and captures another that refers to `x`
  ([record](../../../docs/conformance/compiler-bugs/issue-937-same-variable-twice.json)):
  rejected in generated code, and accepted when the copy has another name.
- A `def` with captures that overloads a plain nested one
  ([record](../../../docs/conformance/compiler-bugs/issue-937-overload-crash.json)):
  the compiler crashes.

## Tested by prediction

A generator wrote random functions of 5 to 11 statements: nested functions
with explicit and default captures of every kind, closures that capture
closures, copies and moves of variables and closures, calls direct and
through generic functions, assignments, loops, branches and early
returns, over a type that prints its copies and its death. A predictor
applied points 3 to 8 and the settled rules to give every printed line.
Its misses taught where what was passed dies, which conventions `ref`
stands for, and that `_ = f^` is only a use. `r_*` are 100 functions
written after that, and recorded here. It was wrong on one: in `r_69` a
closure passes a variable it captures to another closure that captures the
same one by `mut`, which point 6 rejects and the predictor did not look
for. After that change, 384 new functions out of 384 agreed.

A second generator broke the rule once in each program: a move while the
closure is still used, two conflicting arguments, a change of an `imm`
capture, an invalidated reference, and so on. The compiler rejected 352 of
360. Six of the other eight are valid by the rule, which the generator had
misread, and two change a `var` capture, the case left out above.

Points 1, 2 and 9 to 11, and raising, were tested by hand-written probes
only.

## Probes

Most probes share their declarations: `NAME.cases.json` lists the body of
`main` of each, and `NAME.template` the rest. `T` prints when it is copied
(a copy adds 100 to its number) and destroyed, `V` also when it is moved (a
move adds 1000), `M` can only be moved, and `P` holds two of `T`.

- `mk_*`: making a closure; `ca_*`, `df_*`: listed and default captures;
  `ini_*`: values and moves of the variables.
- `us_*`: uses, later changes and lifetimes; `va_CONV_WHAT`: the function
  does `WHAT` to `x` between two calls of a closure that captures it by
  `CONV` (`assign`, `bump`, `copy`, `ref`, or a move: `move`, `movevar`,
  `xset` a move and a new value); `bo_*`: what a body may do with a
  variable.
- `ax_TY_CONV_PARAM`: `f(x)` where `f` captures `x`; `TY` is `I` (`Int`),
  `M` or `T`. `ax_two_*`: two closures in one call; `iv_*`: references
  into a captured collection.
- `ne_X__CAPS`: `g` captures `f` (and `x` or `y`) as `CAPS` says, where
  `f` captures `x` as `X` says.
- `cc_*`, `dt_*`, `st_*`: the closure copied, moved, discarded, stored;
  `rr_*`, `rf_TY_CONV_*`, `ru_*`, `rl_*`, `rd_def_*`: a reference as the result, of a
  variable of the type `TY` captured by `CONV`, of one that is not captured or named in
  another way, and of a `lambda`; `rai_*`: raising.
- `er_WHERE_CONV`: a captured `Error`; `bv_*`: a captured parameter that is passed
  by value.
- `cy_*`: a closure that a function with the bound `Copyable` copies.
- `wi_*`: closures with `with` blocks and dictionaries.
- `lc_*`: closures with list comprehensions and views of a text. A name that a
  comprehension binds is its own, in the body of a closure too, and a `lambda`
  in a comprehension may capture it.
- `pm_*`: closures with `match`, `if case` and `while case`, templates and
  vectors. A name that a pattern gives to a part is captured like a variable,
  and in a body it hides a variable of the same name outside.
- `r_*`: the random functions.

## Status

Steps 1 to 5 of the loop are done. The model agrees with 1,748 of the 1,755
probes of the two folders. `Comptime/Closures` and the modules beside it
replace each closure by a struct whose method takes the variables that it
refers to ([the design](../../../docs/decisions/semantics-closures.md)).
The other 7 are in the `behind.json` of their folder:

- One uses a form that the model reads as a syntax error, a function type with
  parameters of its own in brackets, `def[N: Int](Int) -> None` (`fk_brackets`, #1814).
- One declares a struct inside a function, which the compiler does not support. The
  model reads it as a syntax error (`de_struct_inside`, #1600).
- 4 differ in the settled rules, and most of them without a closure too:
  when a value that is given to an owner at its last use runs its move
  initializer (`cc_copy_last_use`, `cc_copy_later`, `mk_copy_beside_outer`),
  and what a discarded closure keeps alive in a loop (`dt_loop_discard`). They
  are #1594's.
- One is outside the subset: a closure that changes a variable that another
  captured by `var`, as ruled above (`sc_nested_mut_in_var`, #177).

Two kinds of programs are not recorded, since the compiler has a bug there
([compiler-bugs](../../../docs/conformance/compiler-bugs/)): reading a reference to
a variable captured by `imm`, which does not build, and returning a reference to
a variable captured by `var`, which leads to memory that is freed. The model accepts
the first and rejects the second as `escapingReference`.

270 random functions were written for references as results, parameters passed by
value and decorators after the model had their rule. They showed what a default `imm`
may return (`rd_def_*`), which the rule had missed. One other differs: with the list
`{ref}`, the origin `ref[x]` of a parameter `x: Bool` is an error before the capture is.

Step 5 ran fresh programs of the generator above on the compiler and the
model: 3,000 functions in 96 programs, and 200 programs that break the rule
once. Of the valid functions four differ, for three reasons: that of
`cc_copy_last_use`, and two that the rule does not explain either and that
are recorded now:

- `mk_copy_beside_outer`: what is passed for `var y` at the last use of `y`
  runs its move initializer when the closure also refers to a variable
  through a reference. A call does the same with a `ref` name among its
  arguments (`pass_beside_ref` in [transfers](../transfers/README.md)).
- `dt_loop_discard`: a closure whose last use is `_ = f^` in a loop does not
  keep alive what it refers to, though it does with no loop around.

Of the 200, both accept two, which are valid by the rule. Of the other 198
the model gives 194 the same error. One moved a capture away in the body and
used it again, which is fixed (`bo_var_moved_used`), and one is outside the
subset by the ruling above. In the other two a closure captures `x` by `imm`
beside another closure that changes `x`, and changes `x` itself. That is fixed
too (`bo_imm_changed_by_inner`).

120 more programs that break the rule once found two errors reported in the
wrong order (`bo_bad_capture_first`, `bo_ref_moved_in_other_error`), which are
fixed. The model gives 117 the same error, and three are outside the subset by
the ruling above.
