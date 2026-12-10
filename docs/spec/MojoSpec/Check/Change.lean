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

A call records as changed each place it is passed `mut`, or `ref` when
validation may take it as passed mutably, once its operands are checked; a
call that returns a reference passed so changes its origins. A place may be
taken as passed mutably when it may be changed, is a `ref` parameter, whose
mutability is not known where it is passed, or a `ref` binding to one, and
it is not reached through `q^`. A `var` or `deinit` argument that is a
transfer consumes its place, which the call takes once every argument is read
(`consumedArgs`). That invalidates the references into the elements of a
list that the place holds: the `ref` bindings, and the operands of an
enclosing operation that were located before the call.

A subscript `q[i]` of an array `q` that may change changes `q` too, for
the references into an element of a list inside it: Mojo
calls `__getitem__` with a mutable `self`, which invalidates them. A
`read` parameter, or `q` reached through `p^`, passes an immutable one;
a `ref` parameter passes one that may be mutable. Such a reference bound
with `ref` is invalidated apart (`State.interior`): a store through it is
rejected only when it was invalidated before the store's value. A literal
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

:::readable MojoGrimoire.Check.mark MojoGrimoire.Check.invalidatedBy MojoGrimoire.Check.recordChange MojoGrimoire.Check.changePlace MojoGrimoire.Check.consumedArgs MojoGrimoire.Check.changedArgs MojoGrimoire.Check.changedArgs_cons_mutable_place MojoGrimoire.Check.changedArgs_cons_ref_place MojoGrimoire.Check.changedArgs_cons_other
*Rule: changes.* A call consumes each place a `var` or `deinit`
argument transfers,
and changes as a whole each place it is passed `mut`,
and each place it is passed `ref` that validation may take as passed
mutably and that is not reached through `p^`; for a
call that returns a reference passed so, its origins; `append` and `pop`
change their list. A place passed `mut` is changed; one passed `ref` is
changed when validation may take it as passed mutably; an argument passed
by another convention changes no place. Validation records the change once the
call's operands are checked, and marks as invalidated every reference
bound with `ref` whose origin the change invalidates. The mark of an
operand is the number of changes recorded once it is checked.
:::

:::readable MojoGrimoire.Check.subscript
*Rule: subscripts.* Once the index of $`q[i]` is evaluated, $`q` must
not be invalidated by it, and $`q` is passed to `__getitem__`. An array
passed so as a mutable `self` is changed as a whole, as far as the
references into an element of a list inside it go: with
`v: Array[List[Int], 1]`, the subscript in `print(v[0][0], v[0])`
invalidates `v[0][0]` before it is read, and a `ref` binding to
`v[0][0]` is invalidated by any later subscript of `v`. Its `self` is
mutable when its variable may be changed, is a `ref` parameter, whose
mutability Mojo does not know, or is a reference bound with `ref`
that is subscripted so (`refSubscripts`), and when $`q` is not reached
through $`p\,\hat{}` (`subscriptsMutable`). A `read` parameter, and a subscript of a list,
change nothing. The references that such a subscript invalidates are kept
apart from the others, as `State.interior` says.
:::

:::readable MojoGrimoire.Check.requireUnchanged MojoGrimoire.Check.recheckLocs MojoGrimoire.Check.lateLocs MojoGrimoire.Check.lateLocsList MojoGrimoire.Check.locsOf MojoGrimoire.Check.nestedLocs MojoGrimoire.Check.elemLocs MojoGrimoire.Check.elemLocsList MojoGrimoire.Check.literalLocs MojoGrimoire.Check.literalElemLocs MojoGrimoire.Check.literalPlaceLocs MojoGrimoire.Check.literalTransfers MojoGrimoire.Check.operandTransfers MojoGrimoire.Check.transfersIn MojoGrimoire.Check.transfersInList MojoGrimoire.Check.placeTransfers MojoGrimoire.Check.recheckPlaces MojoGrimoire.Check.recheckLiterals MojoGrimoire.Check.recheckArgs MojoGrimoire.Check.firstElemLocs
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
move when `w`'s struct declares `__setitem__`. The first element
of an untyped literal is read again from those places too
(`firstElemLocs`), so `[w[0], take(w^)]` is rejected; its other elements
are rechecked as operands. A place is also
rejected as invalidated when a
change recorded after its mark invalidates it: in `print(xs[0], xs.pop())`, `pop` changes
the list that holds `xs[0]` before `xs[0]` is read. A place located once
$`k` changes were recorded is invalidated when a change recorded since
then invalidates it. A literal operand is built from its elements only
once every operand is evaluated, so what its elements read is read late
too: `print([xs[0]], xs.pop())` is rejected, and so is a literal
argument of a call. A place that a later operand transfers, $`q\,\hat{}`,
is given up only once the literal is built, so `print([b[0]], b^)` runs,
while a call that takes $`q\,\hat{}` runs first. So is a place moved into
a hidden cell as an origin argument of a call that returns a reference:
`len(pick([b[0]], b^))` runs too. A literal among the
elements of a literal, at any depth, is built in its turn as the
enclosing literal is built: it reads its places after the operation's
later operands and the enclosing literal's later elements are evaluated,
which may invalidate them, so `print([[v[0][0]]], v[0])`,
`print([[[v[0][0]]]], v[0])` and `[[v[0][0]], bump(v)]` are rejected. A
transfer among the literal's own elements, $`q\,\hat{}`, moves $`q` only
once the literal is built, so it does not leave the nested literal's
place uninitialized (`literalTransfers`): `print(r > [[b[0]], b^])` runs.
A call that takes $`q\,\hat{}`, among the literal's elements or among
the operation's later operands, runs first (`transfersIn`), so
`[[b[0]], take(b^)]` and `f([[b[0]], b^], take(b^))` are rejected.
Both rejections are checks of the flow phase. A getter with explicit cleanup retains its receiver until the load.
:::

```pins
MojoGrimoire.Check.mark 16116407413061364248

MojoGrimoire.Check.invalidatedBy 2852972620152562543

MojoGrimoire.Check.recordChange 13199362342441365452

MojoGrimoire.Check.changePlace 1647008633633475141

MojoGrimoire.Check.consumedArgs 10565836523716389248

MojoGrimoire.Check.changedArgs 8073634459323568036

MojoGrimoire.Check.changedArgs_cons_mutable_place 11302250883741987930

MojoGrimoire.Check.changedArgs_cons_ref_place 17369443379277453243

MojoGrimoire.Check.changedArgs_cons_other 15784680202456856101

MojoGrimoire.Check.subscript 15151580133602152185

MojoGrimoire.Check.requireUnchanged 12028737197485188174

MojoGrimoire.Check.recheckLocs 7340662547552434269

MojoGrimoire.Check.lateLocs 1261091666323237588

MojoGrimoire.Check.lateLocsList 11594815996987112189

MojoGrimoire.Check.locsOf 15225345381068153908

MojoGrimoire.Check.nestedLocs 834125967918357526

MojoGrimoire.Check.literalLocs 11052949927728528111

MojoGrimoire.Check.recheckPlaces 4165201836783349210

MojoGrimoire.Check.recheckLiterals 17871644084019042286

MojoGrimoire.Check.recheckArgs 13528778529606489231

MojoGrimoire.Check.firstElemLocs 8342332393111714248

MojoGrimoire.Check.elemLocs 12423772339938503887

MojoGrimoire.Check.elemLocsList 4878353539500206686

MojoGrimoire.Check.literalElemLocs 4293338667529439572

MojoGrimoire.Check.literalPlaceLocs 3805900455815661038

MojoGrimoire.Check.literalTransfers 17266458680267057876

MojoGrimoire.Check.operandTransfers 395888100459899631

MojoGrimoire.Check.transfersIn 6790981086449501535

MojoGrimoire.Check.transfersInList 17459148743682329730

MojoGrimoire.Check.placeTransfers 9477078458092092113
```
