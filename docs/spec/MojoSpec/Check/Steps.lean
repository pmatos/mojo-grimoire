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

:::readable MojoGrimoire.Check.argInTurn MojoGrimoire.Check.loadedArgs MojoGrimoire.Check.turnLocs MojoGrimoire.Check.getterLocs MojoGrimoire.Check.slotChanges MojoGrimoire.Check.slotChangesArgs MojoGrimoire.Check.indexGetterForm MojoGrimoire.Check.intIndexGetter?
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
`two(m[ys], mi[idr(ys[0])])` is rejected. In `mr[[m[ys]]] = ys[1]`, and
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
`var`. The getter in the index of an element of an
$`\mathsf{Int}` read late is called when the element is loaded: with
`k` an $`\mathsf{Int}`, `two(k[m[xs]], xs[0])` is rejected.
:::

:::readable MojoGrimoire.Check.SlotEvent MojoGrimoire.Check.SlotPlan MojoGrimoire.Check.SlotPlan.group MojoGrimoire.Check.getterEvents MojoGrimoire.Check.leafEvents MojoGrimoire.Check.literalEvents MojoGrimoire.Check.elementEvents MojoGrimoire.Check.operandEvents
*Definition: the steps of an operation.* Every operand of an operation is
located, and every reference among them, before any of its late getters
is called, but those of an argument evaluated in its turn. In the steps that follow, in operand order (from the right for
a reflected operator), a late getter is called when the operands are
loaded, with the copies, or, passed `mut` and stored back, when they are
read, with the plain places (`loadsBack`). Its own index is read just before it is called, and once
more, when it is passed `mut`, when its setter stores the result back
once the operation is done. A literal operand is built in its turn, from
its elements in their order: a late getter among them is called, a
literal among them built, and any other element copied. A literal taken
as an $`\mathsf{Int}`, as by `range`, is built as a call of its elements,
which calls its getters and then reads them all. Any other operand is in use
until it is copied, for a `var` parameter or a field that takes a copy,
until it is read, for a value passed `read` by value, such as an
$`\mathsf{Int}` or a register-passable struct, and else until the
operation is done.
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
:::

:::readable MojoGrimoire.Check.claimSlots MojoGrimoire.Check.settleOperands MojoGrimoire.Check.recordCall
*Rule: when the changes are made.* The changes of a late getter that is
an operand of an operation are made once that operation's steps are
taken, after every operand is located and before what an enclosing
operation locates later. A reference bound with `ref` into the list is
invalidated for its later uses then: after `ref r = xs[0]`,
`eatv(r, m[xs])` runs, while `two(m[xs], 1)` makes a later `print(r)` a
use of an invalidated reference. Any other call makes its own changes
after those of its late getters. Every change of a statement is made
before the next statement starts, in a loop's body and a branch too.
:::

```pins
MojoGrimoire.Check.slotChanges 6411260302923978344

MojoGrimoire.Check.slotChangesArgs 8065214742674964451

MojoGrimoire.Check.indexGetterForm 2114923682161480737

MojoGrimoire.Check.SlotEvent 10221411033501361813

MojoGrimoire.Check.SlotPlan 6695501109802714799

MojoGrimoire.Check.SlotPlan.group 13915513816913614486

MojoGrimoire.Check.getterEvents 8715073457208784068

MojoGrimoire.Check.leafEvents 2965466521306138328

MojoGrimoire.Check.literalEvents 17698406865528779445

MojoGrimoire.Check.elementEvents 12905588571413270019

MojoGrimoire.Check.operandEvents 9310267804928914964

MojoGrimoire.Check.settleSteps 15449456332717368934

MojoGrimoire.Check.claimSlots 585084204915520472

MojoGrimoire.Check.settleOperands 994267892300395126

MojoGrimoire.Check.recordCall 1235300349852753996

MojoGrimoire.Check.intIndexGetter? 7605796381089426638

MojoGrimoire.Check.argInTurn 11592708198785601091

MojoGrimoire.Check.turnLocs 228623331020481921

MojoGrimoire.Check.getterLocs 11200621046432102634

MojoGrimoire.Check.loadedArgs 15434602147195339846
```
