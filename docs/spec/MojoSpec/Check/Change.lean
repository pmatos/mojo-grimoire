import VersoManual
import MojoGrimoire.Check.Change
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Change`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Changes and late re-checks: readable blocks" =>

:::moduleDocs
:::

The changes that validation records, and the operands it checks again
once every operand of an operation is evaluated.

A call records as changed each place it is passed `mut`, once its
operands are checked; a call that returns a reference passed so changes
its origins. A `ref` parameter promises read-only access, so a place
passed to one is not changed. A `var` or `deinit` argument that is a
transfer consumes its place, which the call takes once every argument is read
(`consumedArgs`); so does a transfer inside a literal argument of a
known type, at any depth (`builtMoves`, `takenArgs`). That invalidates the references into the elements of a
list that the place holds: the `ref` bindings, and the operands of an
enclosing operation that were located before the call.

A subscript `q[i]` changes nothing: an array's `__getitem__` takes
`self` by `ref`. A literal
operand is built only once every operand of its operation is evaluated,
so what its elements read is read late too (`literalLocs`), and a literal
nested in one, at any depth, with them, before the transfers among its
elements move a place (`elemLocs`).

Mojo reads a place operand only once every operand of its operation is
evaluated, and so it reads a call that returns a reference, used as a
value, and a reference argument is used during the call. Each such operand
is checked again then: the places it is read from must still be
initialized, and not invalidated by a change recorded after it was
checked.

:::readable MojoGrimoire.Check.mark MojoGrimoire.Check.invalidatedBy MojoGrimoire.Check.changePlace MojoGrimoire.Check.consumedArgs MojoGrimoire.Check.builtMoves MojoGrimoire.Check.builtMovesList MojoGrimoire.Check.takenArgs MojoGrimoire.Check.changedArgs MojoGrimoire.Check.changedArgs_cons_mutable_place MojoGrimoire.Check.changedArgs_cons_other
*Rule: changes.* A call consumes each place a `var` or `deinit`
argument transfers,
and changes as a whole each place it is passed `mut`; for a
call that returns a reference passed so, the places its origin arguments
point into, as written, so that a place below a reference keeps the
reference's own types (`originPlaces`); `append` and `pop`
change their list. A place passed `mut` is changed; an argument passed
by another convention, `ref` included, changes no place. Validation records the change once the
call's operands are checked, and marks as invalidated every reference
bound with `ref` into a place whose shape the change invalidates. The mark of an
operand is the number of changes recorded once it is checked.
A variable that holds a pointer is marked in the same way when the change
invalidates a place that the pointer may point to.
:::

:::readable MojoGrimoire.Check.subscript
*Rule: subscripts.* Once the index of $`q[i]` is evaluated, $`q` must
not be invalidated by it, and $`q` is passed to `__getitem__`, which
takes it by `ref` and so changes nothing: with `v: Array[List[Int], 1]`,
`print(v[0][0], v[0])` prints `1 [1]`, and a `ref` binding to `v[0][0]`
stays valid across later subscripts of `v`.
:::

:::readable MojoGrimoire.Check.placeDrops MojoGrimoire.Check.exprDrops MojoGrimoire.Check.exprsDrops
The destruction sites inside an expression include those in a receiver
or the callee of an indirect call before those in the arguments, and
those in the base of a subscript before those in the index. The sites
in the operands precede the enclosing operation's own drops. Each
occurrence keeps its position, even when a place occurs again. These
sites identify the ordinary variables that can end on just one path
of a logical expression.
:::

:::readable MojoGrimoire.Check.requireUnchanged MojoGrimoire.Check.shapesInvalidated MojoGrimoire.Check.recheckLocs MojoGrimoire.Check.dropCovered MojoGrimoire.Check.lateLocs MojoGrimoire.Check.calleeParams MojoGrimoire.Check.getterArgLocs MojoGrimoire.Check.locsOf MojoGrimoire.Check.nestedLocs MojoGrimoire.Check.elemLocs MojoGrimoire.Check.elemLocsList MojoGrimoire.Check.literalLocs MojoGrimoire.Check.literalElemLocs MojoGrimoire.Check.standingLocs MojoGrimoire.Check.recheckBuilt MojoGrimoire.Check.literalPlaceLocs MojoGrimoire.Check.literalTransfers MojoGrimoire.Check.operandTransfers MojoGrimoire.Check.transfersIn MojoGrimoire.Check.transfersInList MojoGrimoire.Check.placeTransfers MojoGrimoire.Check.recheckPlaces MojoGrimoire.Check.recheckLiterals MojoGrimoire.Check.recheckArgs MojoGrimoire.Check.viewedLocs
*Rule: places read late.* Mojo reads a place operand only once every
operand of its operation is evaluated, and a place passed by reference is
used during the call. So once the operands are checked, every operand that
is a place must still be initialized: `f(a.id, g(a^))` is a use of `a.id`
after its move. So must every origin of a call that returns a reference
and is a located operand, passed by reference, or read by value, which
Mojo also does only then: `two(first(xs), take(xs^))` and
`print(pick(a, b, True), eat(a^))` are rejected. An origin argument that
is a temporary is left out. A subscript of a struct read late
(`lateGetter`) reads the places among its getter's arguments then, its
receiver among them: `print(w[0], take(w^))` is a use of `w` after its
move when `w`'s struct declares `__setitem__`; it reads none of an
argument that it takes in its turn and builds into a value of its own
(`argTurn`), and what the elements of a literal that it builds when it
is called read once it is built (`getterArgLocs`). An element of an
$`\mathsf{Int}`, `n[i]`, is read late in the same way, with the places its
index reads: `show(n[xs[0]], grow(xs))` is rejected when `grow` changes
`xs`, but not as an element of a literal that stands, which reads it in
its turn; what the getters in its index destroy once they are called,
and every part of it, is not read again (`dropCovered`), and neither is what
dies once a literal among the operands is built. The same rule applies
to the first element of a bare literal, including one passed to `len`.
For example, `[w[0], take(w^)]` is rejected. So is
`[sel(xs[0], y), grow(xs)]` when `sel` returns a reference with both
arguments as origins and `grow` appends to `xs`, even if `sel` chooses
`y`. A place located after $`k` changes must survive every change
recorded since then. In `print(xs[0], xs.pop())`, `pop` changes the list
that holds `xs[0]` before `xs[0]` is read. A literal operand is built from its elements only
once every operand is evaluated, so what its elements read is read late
too: `print([xs[0]], xs.pop())` is rejected, and so is a literal
argument of a call. A place that a later operand transfers, $`q\,\hat{}`,
is given up only once the literal is built, so `print([b[0]], b^)` runs,
while a call that takes $`q\,\hat{}` runs first. So is a place moved into
a hidden cell as an origin argument of a call that returns a reference:
`len(pick([b[0]], b^))` runs too. A literal among the
elements of a literal operand, at any depth, is built in its turn as the
enclosing literal is built: it reads its places after the operation's
later operands and the enclosing literal's later elements are evaluated,
which may invalidate them, so `print([[xs[0]]], xs.pop())` and
`f([[v[0][0]], bump(v)])` are rejected. A literal of which a list or an
array type is expected where it stands, as the value of a declaration,
a typed discard, an assignment or a `return`, builds each literal among its elements, at
any depth, before it evaluates its later elements (`standingLocs`,
`recheckBuilt`): so
`var w: List[List[Int]] = [[v[0][0]], bump(v)]` runs, and gives
`[[1], [2]]` for `v` holding `[[1]]`. Its own places are still read once
it is built, as an operand's are. A
transfer among the literal's own elements, $`q\,\hat{}`, moves $`q` only
once the literal is built, so it does not leave the nested literal's
place uninitialized (`literalTransfers`): `print(r > [[b[0]], b^])` runs.
A call that takes $`q\,\hat{}`, among the literal's elements or among
the operation's later operands, runs first (`transfersIn`), so
`f([[b[0]], take(b^)])` and `f([[b[0]], b^], take(b^))` are rejected,
while `var z: List[List[Int]] = [[b[0]], take(b^)]` runs.
Both rejections are checks of the flow phase. A getter with explicit cleanup retains its receiver until the load.

A getter of a subscript read late is called only once every argument is
located, and the places that it changes are checked in the steps of its
operation (`settleSteps`): `xs.insert(m[xs], xs[0])` is rejected when
the getter of `m` takes its list `mut`. A subscript that is itself the
index of another getter, passed by reference, is called in its turn
instead, so `xs.insert(h[m[ys]], ys[0])` is accepted when the getter of
`h` takes its index `ref`.
A view is read late too: it must still be valid, and so must the elements
that it shows.
:::

```pins
MojoGrimoire.Check.placeDrops 6601084451151138657

MojoGrimoire.Check.exprDrops 13587949533772006830

MojoGrimoire.Check.exprsDrops 12615504915531231823

MojoGrimoire.Check.mark 3295124029763809902

MojoGrimoire.Check.invalidatedBy 9645158915048493760

MojoGrimoire.Check.changePlace 11504781537682128672

MojoGrimoire.Check.consumedArgs 8755673300956428532

MojoGrimoire.Check.builtMoves 5117562993500611979

MojoGrimoire.Check.builtMovesList 15663962466049468063

MojoGrimoire.Check.takenArgs 17595897699198432646

MojoGrimoire.Check.changedArgs 15824785929801419051

MojoGrimoire.Check.changedArgs_cons_mutable_place 11302250883741987930

MojoGrimoire.Check.changedArgs_cons_other 2470007460335894062

MojoGrimoire.Check.subscript 7881735359008697743

MojoGrimoire.Check.requireUnchanged 2176942733294953472

MojoGrimoire.Check.recheckLocs 6790993067982289375

MojoGrimoire.Check.lateLocs 10143544242849282641

MojoGrimoire.Check.locsOf 432649671253832228

MojoGrimoire.Check.nestedLocs 2103134928815743318

MojoGrimoire.Check.literalLocs 4583675820385524574

MojoGrimoire.Check.recheckPlaces 2539132271786301990

MojoGrimoire.Check.recheckLiterals 9991584012761870943

MojoGrimoire.Check.recheckArgs 4795923873777625322

MojoGrimoire.Check.elemLocs 9843469284157167611

MojoGrimoire.Check.elemLocsList 13306881033162811578

MojoGrimoire.Check.literalElemLocs 10854118387052819266

MojoGrimoire.Check.literalPlaceLocs 4141254492127926513

MojoGrimoire.Check.literalTransfers 5820875064874043608

MojoGrimoire.Check.operandTransfers 17662487908461569473

MojoGrimoire.Check.transfersIn 1865781822480368558

MojoGrimoire.Check.transfersInList 11187100508336356124

MojoGrimoire.Check.placeTransfers 1888297750235662439

MojoGrimoire.Check.recheckBuilt 8502697966037106924

MojoGrimoire.Check.standingLocs 16914517389077836574

MojoGrimoire.Check.dropCovered 2278894970800471975

MojoGrimoire.Check.shapesInvalidated 9939130314108495925

MojoGrimoire.Check.calleeParams 7044324003262474580

MojoGrimoire.Check.getterArgLocs 11512054390920888132

MojoGrimoire.Check.viewedLocs 11981920120493261126
```
