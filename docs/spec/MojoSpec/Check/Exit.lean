import VersoManual
import MojoGrimoire.Check.Exit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Exit`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Ends, exits, joins and loops: readable blocks" =>

:::moduleDocs
:::

What the checking of statements and blocks needs where variables end,
where a function returns, where two branches join and after a loop's body
(`MojoGrimoire.Check.Stmt`, `MojoGrimoire.Check.Block`).

Where a variable ends, at the end of its block or when the function
returns, the parts it still holds are destroyed. Mojo destroys a
struct whole, so a variable may not end with a field moved out and not
assigned again while it still holds a part, nor partly built on some path,
with a field never assigned while it holds another. A variable that holds nothing may end, unless a field was
moved out of a part held whole. The `self` of `__deinit__` is the
exception: its own fields may stay moved out, since it is being destroyed
field by field. When a function returns, its `mut` parameters and the
`self` of `__init__` must be wholly initialized, since the caller holds
them.

After an `if`, a part of a variable is initialized only when every branch
reaching the join leaves it initialized. A reference is invalidated
when any such branch invalidates it. A loop body
that can reach its end must leave initialized every part that was
initialized before the loop, and may not leave a field moved out that was
initialized before the loop and not moved out, or its next iteration would
use a moved value: like Mojo, validation reports that as a use of an
uninitialized value. Before the loop means before its condition, which
runs again at the start of each iteration, so a part that the condition
moves out must be assigned again by the body.

:::readable MojoGrimoire.Check.holdsAll
*Definition: holding a part whole.* The parts $`H` hold all of the part
$`q` when one of them is at or above $`q`, or $`q` is a struct and they
hold each of its fields. A part held whole whose field was moved out and
assigned again is recorded as its fields, which hold all of it.
:::

:::readable MojoGrimoire.Check.requireDeinitable MojoGrimoire.Check.holdsMemory MojoGrimoire.Check.checkAbandoned
*Rule: a value that may not be destroyed.* A value of a type parameter
whose bound lacks `Deinitable` (`lacksBound`) may not reach a point where
it would be destroyed: an owned variable, a `var` parameter or a local,
that still holds it when its scope ends or the function returns, or when
an assignment replaces it whole, and a call's result that nothing takes,
dropped by an expression statement, by `_ = e` or after `print`. Each is
$`\mathsf{missingExplicitDestruction}`, an error of the flow phase, named
after the variable or `(expression temporary)`. Moving the value into
another owner, `y = x^`, a `var` argument or a `return`, hands the
obligation on. The same holds for memory that must be given away
(`givenAway`), and for the `self` of a `__deinit__` that has such memory in a
field and does not give it away.
An argument for `*xs` may be destroyed whatever its bound is.
:::

:::readable MojoGrimoire.Check.partlyBuilt MojoGrimoire.Check.cannotEnd MojoGrimoire.Check.checkEnd
*Rule: the end of a variable.* An owned variable that still holds a value
of a type parameter must be one that may be destroyed (`checkAbandoned`).
Mojo destroys a struct whole, so a
variable may not end when it still holds a part, in $`H`, and a field is
in $`M`, moved out and not assigned again, or $`\epsilon` is in both
$`M` and $`P`, so that it was moved out whole and then built from its
fields. A variable that holds nothing may end with fields moved out, since
nothing of it is destroyed, unless a field in $`M` is at or below a
touched part in $`T`: a field moved out of a part held whole, or out of
one whose inside was assigned. Nor may it end partly built, however it got
there, a provisional rule that Appendix A lists as a divergence. A tuple
that a pattern takes apart may end with some of its elements moved out. It is partly built when a part $`u` in $`U` and a
different part $`h` in $`H` meet: disjoint, or $`h` above $`u`, or
$`u` above $`h` while $`H` does not hold all of $`u`; or when a piece
in $`P` with a part of $`U` at or above it has a part of $`H` at,
above or below it. Since $`U`, $`H` and $`P` hold what may be so on
some path, a field uninitialized on one path and held on another counts,
as Mojo counts a field moved out on one path only. A part held
whole on every path that holds it does not, as for a variable assigned
whole in only one branch; a part built from its fields is a piece, which
counts even when the join of $`H` folded its fields into it. This
rejects a struct built in only one branch of an `if`, even wholly, or in
a loop, and a struct whose fields are all `Int`s too. The `self` of
`__init__` built wholly in one branch is not, since it is whole once its
fields are, and is no piece then. The `self` of
`__deinit__` is destroyed field by field: each of its fields is a value
of its own, which may stay moved out. If a direct field was moved whole
and then rebuilt through its subfields, it cannot end while any of that
field is held, even when every subfield was assigned. Overwriting the
rebuilt field would end it too. Assigning the whole field directly after
the move restores it. Each error is
$`\mathsf{partiallyDestroyed}`.
It is a check of the flow phase's last stage, `ends` (`flowThrowAt`),
which the type phase skips: Mojo reports it after a function's
other flow errors.
:::

:::readable MojoGrimoire.Check.checkExit
*Rule: a return.* When a function returns, each `mut` parameter, the
`self` of `__init__` and the `out` parameter that is a function's result
must hold a whole value, since the caller holds them. The `out` result
starts in a fresh cell that holds nothing, and a return that leaves it so
is a use of the variable, $`\mathsf{uninitializedUse}`, as Mojo reports:
the rule names it apart from a `self`, whose wholly unset value is
$`\mathsf{uninitializedAtExit}` naming a field. A value built field by
field, with a piece in $`P`, is $`\mathsf{uninitializedAtExit}` too, or a
use of the variable when it is itself the only piece and nothing of it is
uninitialized. The `mut` parameters are checked in their order, then the
constructing ones, the `self` of `__init__` and the `out` results, as
Mojo reports them. Every variable must then be allowed to end; the
parameters are checked first, since Mojo reports a parameter left
uninitialized before a variable that may not end.
The whole check is the flow phase's, a use's stage, but for a variable
that may not end, which is the last stage's.
:::

:::readable MojoGrimoire.Check.endScope
*Rule: the end of a scope.* The variables a block declared end with it,
each checked as above if the end of the block is reached, and leave the
sets of invalidated references.
:::

:::readable MojoGrimoire.Check.joinUninit MojoGrimoire.Check.joinMay MojoGrimoire.Check.joinStates
*Rule: joining branches.* After an `if`, a part is uninitialized when
either branch leaves it so, and may hold a value when either branch may;
$`M`, $`T` and $`P` are the unions of the branches' sets, and
a reference is invalidated when either branch invalidates it. A branch
that cannot run or cannot reach its end does not count. A loop
joins $`M`, $`H`, $`T` and $`P` the same way, as described below.
:::

:::readable MojoGrimoire.Check.checkJoinEnds
*Rule: a value destroyed at a join.* When both branches of an `if` reach
their end and an owned variable holds its value after one branch only,
the join destroys it after the other, so it must be one that may be
destroyed (`checkAbandoned`).
:::

:::readable MojoGrimoire.Check.initialized_uninitialize MojoGrimoire.Check.initialized_join
Marking a part uninitialized also removes definite initialization from
its ancestors and descendants. After two paths join, a field or nested
part is definitely initialized exactly when both paths left it initialized.
:::

:::readable MojoGrimoire.Check.checkLoop
*Rule: loops.* A loop body that can reach its end must leave initialized
every part that was initialized before the loop, and may not add to $`M` a
part that was initialized before it, or its next iteration would use a
moved value. Before the loop is before its test, which runs again at the
start of the next iteration, so a part the test moves out must be
assigned again by the body. A part uninitialized before the loop may be assigned and
moved out in each iteration. As Mojo does, validation reports such a part as a use of an uninitialized value.
The check is the flow phase's.
:::

:::readable MojoGrimoire.Check.joinEdge MojoGrimoire.Check.joinWithEdge MojoGrimoire.Check.checkLoopExit MojoGrimoire.Check.Stmt.ownExits MojoGrimoire.Check.blockOwnExits MojoGrimoire.Check.stmtExitFrom MojoGrimoire.Check.blockExitFrom MojoGrimoire.Check.stmtExitOutside MojoGrimoire.Check.blockExitOutside_cons MojoGrimoire.Check.blockExitOutside_quiet MojoGrimoire.Check.blockExitOutside MojoGrimoire.Check.exitOutside MojoGrimoire.Check.exitOutside_nil
*Rule: leaving a loop's body.* At a `break` or a `continue` that can be
reached inside a loop's body, the variables declared in the body end,
each checked as at the end of its scope; what is left, the variables in
scope outside the body and the invalidated references among them, joins
what the loop's other statements of the same kind leave, as two branches
join (`joinEdge`), and the point after it cannot be reached. One that no
loop holds changes nothing, and the point after it can be reached. The
first such that can be reached in a function's body, in the order of the
text, is `notInLoop` (`exitOutside`), which the body reports before a
missing return and every other error of the flow phase. The failure of a case
leaves the case in the same way, for the cases after it. Only possible
arms count. A return ends the path. A loop with an
always true test can fall through only at a reachable `break` of its
own. A `continue` skips the remainder of the current iteration.
:::

:::readable MojoGrimoire.Check.Stmt.anyExit MojoGrimoire.Check.blockAnyExit MojoGrimoire.Check.Stmt.ownExits_of_anyExit MojoGrimoire.Check.blockOwnExits_of_anyExit
A statement or a block holds a `break` or a `continue` of any loop when
it is one, or an `if` or a loop holds one in a block. One that holds none
holds none of the loop around it either.
:::

```pins
MojoGrimoire.Check.holdsMemory 10016958696134744025

MojoGrimoire.Check.holdsAll 11710467024586152633

MojoGrimoire.Check.partlyBuilt 16407882392755658731

MojoGrimoire.Check.cannotEnd 7255664204388623649

MojoGrimoire.Check.checkEnd 679288444424958828

MojoGrimoire.Check.checkExit 9030089493243065655

MojoGrimoire.Check.endScope 12457233446479169229

MojoGrimoire.Check.joinUninit 9985997485344381992

MojoGrimoire.Check.joinMay 2602750657888549283

MojoGrimoire.Check.joinStates 10283930027099134827

MojoGrimoire.Check.initialized_uninitialize 8344931726536368034

MojoGrimoire.Check.initialized_join 591734202313884487

MojoGrimoire.Check.checkLoop 11396507266711408788

MojoGrimoire.Check.joinEdge 1412887956593120456

MojoGrimoire.Check.joinWithEdge 7073354676569767692

MojoGrimoire.Check.checkLoopExit 18418765326926082934

MojoGrimoire.Check.Stmt.ownExits 7313151981300807427

MojoGrimoire.Check.blockOwnExits 8769410259903890125

MojoGrimoire.Check.stmtExitOutside 5612920460655732785

MojoGrimoire.Check.blockExitOutside_quiet 14559668232921739972

MojoGrimoire.Check.blockExitOutside 4276389759793498380

MojoGrimoire.Check.exitOutside 329017127443138001

MojoGrimoire.Check.exitOutside_nil 5072605202673060490

MojoGrimoire.Check.Stmt.anyExit 15155209601211640765

MojoGrimoire.Check.blockAnyExit 16226608900701976987

MojoGrimoire.Check.Stmt.ownExits_of_anyExit 4981185021310559180

MojoGrimoire.Check.blockOwnExits_of_anyExit 574277542639784457

MojoGrimoire.Check.stmtExitFrom 663655864659782822

MojoGrimoire.Check.blockExitFrom 17713415639750351432

MojoGrimoire.Check.blockExitOutside_cons 10942989881245224558

MojoGrimoire.Check.requireDeinitable 13083521147133275556

MojoGrimoire.Check.checkAbandoned 7238383299742644550

MojoGrimoire.Check.checkJoinEnds 11395164994509622053
```
