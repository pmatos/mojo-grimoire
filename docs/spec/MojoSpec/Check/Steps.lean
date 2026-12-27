import VersoManual
import MojoGrimoire.Check.Steps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Steps`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "References that late getters invalidate: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.argInTurn MojoGrimoire.Check.loadedArgs MojoGrimoire.Check.slotChanges MojoGrimoire.Check.slotChangesArgs MojoGrimoire.Check.slotMoves MojoGrimoire.Check.slotMovesArgs MojoGrimoire.Check.getterArgParts MojoGrimoire.Check.getterParts MojoGrimoire.Check.intIndexGetter? MojoGrimoire.Check.lateLane
*Definition: the changes of late getters.* A late getter whose
`__getitem__` takes a place `mut` changes that place when it is called,
whatever its body does: with `mn[xs]` such a getter that leaves `xs` as
it is, `two(mn[xs], xs[0])` is rejected. A late getter among the
arguments of a late getter is called first, at the same point, and so is
one among the elements of a literal. An argument that a late getter, or
the setter that `s[I] = V` calls when its getter does, takes `ref` as its
index, a late getter, a literal or a call that returns a value, is
evaluated in its turn instead, with the late getters in it, which make their changes then,
as a nested call makes its own, before the operands after it are located.
A reference located before it is invalidated, and so is one bound with
`ref` before the operation and used after it, and the call does not read
it again when it reads or loads its arguments: `two(ys[0], mr[[m[ys]]])`
and `incb(ys[0], mr[[m[ys]]])` are rejected, where the getter of `mr`
takes its list `ref`, and so is `two(mr[[m[ys]]], r)` after
`ref r = ys[0]`, while `two(mr[[m[ys]]], ys[0])` runs. Such a literal is
built in its turn, in the steps of a literal, and is not read again:
`two(mr[[r, m[ys]]], 1)` runs, while `two(mr[[m[ys], r]], 1)` is
rejected. What it reads is no reference of the operation then: with the
getter of `mi` taking an $`\mathsf{Int}` `ref`, `two(m[ys], mi[[ys[0]]])`
runs, while a place passed so stays a reference until the getter is
called, and `two(m[xs], mi[xs[0]])` is rejected; so does a call that
returns a reference, and with `idr` returning the reference it takes,
`two(m[ys], mi[idr(ys[0])])` is rejected, and so does a late getter that
returns a reference, called in its turn. A late getter so taken is
called then, before a later operand calls its own: with the getter of `g`
taking an $`\mathsf{Int}` by value, `two(mi[g[ys[0]]], f(m[ys]))` and
`two(mi[[g[ys[0]]]], f(m[ys]))` call the getter of `g` first, then that
of `m`, then that of `mi`, and both run. In `mr[[m[ys]]] = ys[1]`, and
in `mlb[[m[ys]]] = ys[1]`, where only the getter takes the index `ref`,
the index is built before the value is located, and both run; a literal
that the getter takes by value, as with `mrr`, or with `ma2`, whose setter
takes it `ref`, or passed to a setter called by name, as in
`mr.__setitem__([m[ys]], ys[1])`, is not, and all three are rejected. A
late getter as the index is called so too: `ma1[m[ys]] = ys[0]` runs, while
`mip[m[ys]] = ys[0]`, whose getter takes its $`\mathsf{Int}` by value, is
rejected. A literal that a late getter takes otherwise is built when the
getter is called, and reads its elements then, so a late getter called
before invalidates them: `two(m[ys], mrr[[ys[0]]])` is rejected, and so is
`two(m[ys], mlv[[ys[0]]])`, where the getter of `mlv` takes its list
`var`, and so are `two(mrr[[ys[0]]], f(m[ys]))` and
`two(mlv[[ys[0]]], f(m[ys]))`, where the nested call runs first. The
index of a late getter passed `mut` and stored back is read again once
the operation is done, so it is still in use when a late getter that
takes it changes its places: with the getter of `gm` taking `self` and
its index `mut`, `print(gm[mip[gm.l[0]]])` is rejected. The getter in the index of an element of an
$`\mathsf{Int}` read late is called when the element is loaded: with
`k` an $`\mathsf{Int}`, `two(k[m[xs]], xs[0])` is rejected.
:::

:::readable MojoGrimoire.Check.SlotEvent MojoGrimoire.Check.SlotPlan MojoGrimoire.Check.SlotPlan.group MojoGrimoire.Check.getterEvents MojoGrimoire.Check.leafEvents MojoGrimoire.Check.literalEvents MojoGrimoire.Check.elementEvents MojoGrimoire.Check.movedOperand MojoGrimoire.Check.operandEvents
*Definition: the steps of an operation.* Every operand of an operation is
located, and every reference among them, before any of its late getters
is called, but those of an argument evaluated in its turn. In the steps that follow, in operand order (from the right for
a reflected operator), a late getter is called when the operands are
loaded, with the copies, or, passed `mut` and stored back, when they are
read, with the plain places (`loadsBack`). The getter in the index of an
element of an $`\mathsf{Int}` passed `mut` is called again when the
element is stored back, so what it reads is still in use when it changes
its places: `inca(k[gl[gl.l[0]]], 1)`, where the getter of `gl` takes
`self` `mut`, is rejected. Its own index is read just before it is called, and once
more, when it is passed `mut`, when its setter stores the result back
once the operation is done. A literal operand is built in its turn, from
its elements in their order: a late getter among them is called, a
literal among them built, and any other element copied. A late getter
that returns a reference is called then too, but its reference is read
only once the innermost literal that holds it is built, so what its
index reads is in use until then: `[gi[xs[0]], m[xs]]` is rejected,
where the getter of `gi` returns a reference to its index, while
`[[gi[xs[0]]], [m[xs]]]` runs. A literal taken
as an $`\mathsf{Int}`, as by `range`, is built as a call of its elements,
which calls its getters and then reads them all. A literal of one
$`\mathsf{Int}` that holds no getter, passed to a call, is built with the
copies, so its use ends then: `inca(m[xs], [xs[0]])` runs, where the
getter of `m` takes `xs` `mut`. Any other operand is in use
until it is copied, for a `var` parameter or a field that takes a copy,
until it is read, for a value passed `read` by value, such as an
$`\mathsf{Int}` or a register-passable struct, and else until the
operation is done. A transfer is read last (`movedOperand`).
:::

:::readable MojoGrimoire.Check.settleSteps
*Rule: references that late getters invalidate.* A late getter's change
invalidates every reference into an element of a list that a place it
changes holds, among the operands still in use when it is called. So
`two(m[xs], xs[0])` and `eatv(m[xs], xs[0])` are rejected, where the
getter of `m` takes `xs` `mut` and `eatv` takes two `var` arguments, while
`eatv(xs[0], m[xs])` runs: `xs[0]` is copied before the getter is
called. Passed `mut`, the getter is called with the plain places, so
`incb(xs[0], m[xs])`, which takes its second argument `mut`, runs, but
`inca(m[xs], xs[0])`, which takes the first, is rejected. A `String` or a
struct that is not register-passable, passed `read`, is in use until the
operation is done. A literal operand built before the getter is called
copies its elements first: `lst2([xs[0]], m[xs])` runs, and
`lst(m[xs], [xs[0]])` and `print([m[xs], xs[0]])` are rejected, while
`print([xs[0], m[xs]])` runs, as the literal copies `xs[0]` before it
calls the getter. The same holds for a struct's method, a construction, a
function value, `print`, `String`, `len`, an operator, a comparison and
`s[I] op= V` through a setter, in `ma[xs] += xs[0]`. A nested call runs before the operands are loaded, in
the order of the text: `two(f(m[xs]), xs[0])` runs, and
`two(xs[0], f(m[xs]))` is rejected. In `range(1, [xs[0], m[xs]])` the
literal still reads `xs[0]` once its getter is called, which is rejected,
while in `range([xs[0], 1], m[xs])` it reads it before.

A late getter moves what its arguments transfer when it is called (`slotMoves`).
So `print([c.n, 1], a[c^])` runs, as the literal is built before the getter
of `a` takes `c`, and `print(c.n, a[c^])` is a use of an uninitialized value.
:::

:::readable MojoGrimoire.Check.claimSlots MojoGrimoire.Check.settleOperands MojoGrimoire.Check.recordCall MojoGrimoire.Check.waits MojoGrimoire.Check.takePlaces
*Rule: when the changes are made.* The changes of a late getter that is
an operand of an operation are made once that operation's steps are
taken, after every operand is located and before what an enclosing
operation locates later. A reference bound with `ref` into the list is
invalidated for its later uses then: after `ref r = xs[0]`,
`eatv(r, m[xs])` runs, while `two(m[xs], 1)` makes a later `print(r)` a
use of an invalidated reference. Any other call makes its own changes
after those of its late getters. The places that a late getter takes by a transfer
move then too, unless the getter may raise or belongs to an element of a literal
that stands: it does not wait there (`waits`, `takePlaces`). Every change of a statement is made
before the next statement starts, in a loop's body and a branch too.
:::

:::readable MojoGrimoire.Check.rejectOwed
*Rule: a late getter that may not raise.* The call of a late getter that
is an operand is made with the operation that takes it. So where nothing
may raise, a getter that raises is `raisingCall` only once every operand
of the operation is checked and the operation itself has no error: with a
getter of `s` that raises, `two(s[1], zz)` is `unknownVariable`, and
`two(s[1], "a")` is `typeMismatch` if `two` takes two $`\mathsf{Int}`s.
A call that is not such a getter is `raisingCall` in its turn.
:::

```pins
MojoGrimoire.Check.slotChanges 16558034362631200133

MojoGrimoire.Check.slotChangesArgs 13546776210937234584

MojoGrimoire.Check.SlotEvent 7656308768268913092

MojoGrimoire.Check.SlotPlan 8583735302633491662

MojoGrimoire.Check.SlotPlan.group 8662863696169568299

MojoGrimoire.Check.getterEvents 7843614319293556231

MojoGrimoire.Check.leafEvents 3246175330625563223

MojoGrimoire.Check.literalEvents 16078663562183679635

MojoGrimoire.Check.elementEvents 18209526267415833758

MojoGrimoire.Check.operandEvents 3302373284740340804

MojoGrimoire.Check.settleSteps 4627041030524771484

MojoGrimoire.Check.claimSlots 10239266382849139590

MojoGrimoire.Check.settleOperands 6514795425526002059

MojoGrimoire.Check.recordCall 1030399619750889116

MojoGrimoire.Check.intIndexGetter? 6763664372650148284

MojoGrimoire.Check.argInTurn 13661630260101970179

MojoGrimoire.Check.loadedArgs 10624777819937417308

MojoGrimoire.Check.getterArgParts 6751416313569229277

MojoGrimoire.Check.getterParts 296748587956506125

MojoGrimoire.Check.rejectOwed 4735552658890865603

MojoGrimoire.Check.lateLane 17998050701392300091

MojoGrimoire.Check.slotMoves 9035572358858147038

MojoGrimoire.Check.slotMovesArgs 10136892855450643060

MojoGrimoire.Check.movedOperand 8961450632301995861

MojoGrimoire.Check.waits 3665268237481515389

MojoGrimoire.Check.takePlaces 7856341031472259513
```
