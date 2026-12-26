import VersoManual
import MojoGrimoire.Elab.Slots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Slots`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Slots: readable blocks" =>

:::moduleDocs
:::

The slots of a function, the units that the destruction of values destroys
on their own, and the slots that a use, an assignment or a transfer of a
place touches.

:::readable MojoGrimoire.Elab.Slots MojoGrimoire.Elab.Slots.within MojoGrimoire.Elab.graftPlace MojoGrimoire.Elab.heldAlias MojoGrimoire.Elab.Slots.held MojoGrimoire.Elab.Slots.of MojoGrimoire.Elab.Slots.isSlot MojoGrimoire.Elab.Slots.defines MojoGrimoire.Elab.Slots.above MojoGrimoire.Elab.Slots.movesOf MojoGrimoire.Elab.transferSlots MojoGrimoire.Elab.Slots.atReturn MojoGrimoire.Elab.Slots.retDest
*Definition: slots.* A slot is what the destruction of values destroys on its own. It is
a variable, except in `__deinit__`, where each field $`f` of `self` is
the slot $`\mathit{self}.f`, and so is each field of a `deinit` parameter
of another method. A field that a statement assigns is a slot of
its own too, and so is a field inside a field of a variable that dies
field by field: the value an assignment replaces dies at its last use,
which may lie before the assignment. A use of a place touches the slot of its
variable, through any $`p\,\hat{}` on the way, and every assigned part
that holds the place or lies in it; in `__deinit__`, a use of $`\mathit{self}.f.\ldots` touches
$`\mathit{self}.f` and the assigned parts that hold the place or lie in
it, and a use of `self` itself touches every field and every assigned
part. A
place is a slot when transferring it or assigning to it moves or defines
it: a variable, other than `self` in `__deinit__`, a field of `self`
there, or an assigned part. An assignment defines the slot and the parts
below it, and, while it writes a proper part, the slot of the variable and
the parts above the part stay live; for a part inside a field of a
variable that dies field by field, the slot of the field and the parts
above the part stay live, and the field itself has no slot above it. A
transfer of a slot moves the slot and the parts below it away. A
reference is no slot: a use of it touches every slot it may point into, so
that their values live as long as it is used. A reference bound to a
place with no subscript on the way is used through its parts: a use of
$`r.p` touches the slots that a use of that part of the place touches, so
that a part never used through the reference dies at its own last use. A
reference also records the
places it may point into, with each reference among them replaced by its
own, so that a value built in place can be told apart from them. The `mut`
parameters whose
values are dropped, `self` among them, are kept: the caller reads them once
the function returns; so is each assigned part of one, and of an `out`
parameter. Inside a loop's body, the slots live after the innermost loop and those live at its next test are where a `break` and a
`continue` go, and in a case of a `match` those live at the cases after it are
where the case goes when it fails. A `return` with a value gives a new value to the `self` of
an initializer and its assigned parts, so they are not live at it
(`atReturn`): the old value dies at its last use, as the value an
assignment replaces does. In a function that returns a reference,
`return x` only locates the variable $`x`. While a cleanup runs, the value of
a pending `return` is a slot too, which the caller reads unless the cleanup
leaves another way. The slots also tell which variables may hold no value and which hold a pointer to any origin.
:::

:::readable MojoGrimoire.Elab.looksAtAny MojoGrimoire.Elab.Slots.looksAt MojoGrimoire.Elab.Slots.named MojoGrimoire.Elab.Slots.discarded
*Rule: looking at a pointer to any origin.* A variable whose type is a pointer with the origin
`MutUnsafeAnyOrigin` or `ImmUnsafeAnyOrigin` is only looked at where an expression names it, and so is
what `p.unsafe_offset(i)` or a cast makes of it. Looking at it uses none of the places that it may point to.
The statement `_ = o` looks at any other variable that holds such a pointer, as an `Optional` does.
:::

:::readable MojoGrimoire.Elab.Exits MojoGrimoire.Elab.Exits.at MojoGrimoire.Elab.Raising MojoGrimoire.Elab.Slots.keptOut MojoGrimoire.Elab.Slots.wayOn MojoGrimoire.Elab.Slots.keptBy MojoGrimoire.Elab.Slots.raiseDest MojoGrimoire.Elab.Slots.wayDest MojoGrimoire.Elab.Slots.armExits MojoGrimoire.Elab.blockEnd MojoGrimoire.Elab.Slots.yesArm MojoGrimoire.Elab.Slots.noArm MojoGrimoire.Elab.Slots.atLoop MojoGrimoire.Elab.Slots.jumps MojoGrimoire.Elab.wayOn_jumps MojoGrimoire.Elab.head_ne
*Definition: where the ways out go.* The error of a `raise` leaves the
function, goes to the handler or the cleanup around it, or passes the
handler beside it (`Slots.wayOn`). When it leaves the function, the slots live
there are the kept ones but the value that an initializer would have
returned, which dies first, with the fields it holds. In the protected
body of a `try`, the error jumps to the slots live where the handler starts. In the `else` clause of a `try`, which that
handler does not protect, it goes where an error of the whole `try` does: to
the handler or the cleanup around the `try`, or out of the function. So in

```
try:
    try:
        check(1)
    except:
        print("inner")
    else:
        check(2)
        x = T(20)
except:
    use(x)
```

the old value of `x` lives until `check(2)` returns, and the outer handler
uses it when `check(2)` raises.

In the body of a `finally`, an error, a `return`, a `break` and a `continue`
all go to the cleanup first. The slots live there are those that the cleanup
uses, and those live where that way goes on to afterwards: the next cleanup,
the loop, a handler, or outside the function (`Slots.keptBy`). They differ from one way to
the next, so a value may die before the cleanup on one way and after it on
another. In the body of a `with` that has an `__exit__` for errors, each way
but that of an error goes to the plain `__exit__` first. The normal end of a
body with a cleanup goes on to the cleanup, and that of a body with an `else`
clause to that clause (`blockEnd`). The body of a loop
gives `break` and `continue` new destinations
and leaves the others as they are, and a case of a `match` gives one to its
failure.
:::

:::readable MojoGrimoire.Elab.OriginStep MojoGrimoire.Elab.Origin
*Definition: origins.* An origin of a reference has a place that the
reference points to, or to something inside, and the steps that the program
writes to get there: a field, or an element of a list. An element of an array
is no step. With `ref r = self.a`, the origin `r.n` has the place `self.a.n`
and the steps `a` and `n`. The two differ when a call returns a reference: it
may point to any part of the places that its origin names, so its origins
are whole, and a part of it has the whole place. If
`wv(ref self) -> ref [self] V` returns `self.v`, then `self.wv().b` has the
place `self` and the step `b`.
:::

:::readable MojoGrimoire.Elab.placeOverlaps MojoGrimoire.Elab.belowPlace MojoGrimoire.Elab.belowPlace_self MojoGrimoire.Elab.Slots.partsUnder MojoGrimoire.Elab.Slots.partsIn MojoGrimoire.Elab.Slots.isPart MojoGrimoire.Elab.slotPlace
*Definition: parts and overlaps.* Two places overlap when
their roots are the same and one path is a prefix of the other; a place
lies strictly below another when its path is longer, with the same root,
and the other's path is a prefix of it; no place lies below itself. The
assigned parts under a variable are those whose root is the variable, and
those in a slot are those strictly below it; a place is one of the
assigned parts when transferring or assigning to it can make it a slot of
its own.
:::

```pins
MojoGrimoire.Elab.Slots.noArm 5837091715416109989

MojoGrimoire.Elab.Slots.yesArm 4655124403564335585

MojoGrimoire.Elab.Slots.raiseDest 15432473459446007221

MojoGrimoire.Elab.Slots.keptOut 12011195631424184013

MojoGrimoire.Elab.Raising 2394944232087128838

MojoGrimoire.Elab.Exits 16320590101041568838

MojoGrimoire.Elab.Slots 12414673818298921622

MojoGrimoire.Elab.Slots.within 4008739346679049866

MojoGrimoire.Elab.graftPlace 1068863186513290898

MojoGrimoire.Elab.Slots.of 15567705548614629185

MojoGrimoire.Elab.Slots.isSlot 744540327128398368

MojoGrimoire.Elab.Slots.defines 623268986514801374

MojoGrimoire.Elab.Slots.above 3693846731361696588

MojoGrimoire.Elab.Slots.movesOf 2597760509849040838

MojoGrimoire.Elab.transferSlots 12756775529545464699

MojoGrimoire.Elab.placeOverlaps 18154442424619630779

MojoGrimoire.Elab.belowPlace 17236942304905597300

MojoGrimoire.Elab.belowPlace_self 6694210611469408662

MojoGrimoire.Elab.Slots.partsUnder 5709614614474318701

MojoGrimoire.Elab.Slots.partsIn 7117381328934185968

MojoGrimoire.Elab.Slots.isPart 17624416003301150712

MojoGrimoire.Elab.slotPlace 3182349224633420629

MojoGrimoire.Elab.OriginStep 13585085015584802815

MojoGrimoire.Elab.Origin 10138257175113876608

MojoGrimoire.Elab.Slots.atReturn 17552865223684376140

MojoGrimoire.Elab.Slots.retDest 6215087175353868227

MojoGrimoire.Elab.Exits.at 17167051451549349232

MojoGrimoire.Elab.Slots.wayDest 13272113537435911598

MojoGrimoire.Elab.Slots.armExits 17969298901032758676

MojoGrimoire.Elab.Slots.atLoop 4909270911290499604

MojoGrimoire.Elab.Slots.jumps 17921534960020082599

MojoGrimoire.Elab.blockEnd 16441405773658480423

MojoGrimoire.Elab.Slots.wayOn 6111915836310461246

MojoGrimoire.Elab.Slots.keptBy 11458476148822023005

MojoGrimoire.Elab.wayOn_jumps 13559635704977562728

MojoGrimoire.Elab.head_ne 9089732536780691563

MojoGrimoire.Elab.heldAlias 2678218642654207799

MojoGrimoire.Elab.Slots.held 11749656946749412027


MojoGrimoire.Elab.looksAtAny 2776114450355802674

MojoGrimoire.Elab.Slots.looksAt 13592295969720237571

MojoGrimoire.Elab.Slots.named 11508870558347262889

MojoGrimoire.Elab.Slots.discarded 11649253419396900662
```
