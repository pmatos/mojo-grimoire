import VersoManual
import MojoGrimoire.Elab.MustCtx
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.MustCtx`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Which operations depend on later writes" =>

:::moduleDocs
:::

The parts that an assignment leaves in a variable can depend on the
writes that follow. Evaluating its operands has no such dependence.
In each result below, the slots live after the operation stay fixed.

:::readable MojoGrimoire.Elab.MustCtx.consumed MojoGrimoire.Elab.MustCtx.list MojoGrimoire.Elab.MustCtx.index MojoGrimoire.Elab.MustCtx.transferred MojoGrimoire.Elab.MustCtx.moved
*Theorem.* Changing which slots are known to be written later leaves
the moves of a statement unchanged. This includes transfers by consuming
methods inside arguments and subscript indices.
:::

:::readable MojoGrimoire.Elab.MustCtx.direct MojoGrimoire.Elab.MustCtx.args MojoGrimoire.Elab.MustCtx.places MojoGrimoire.Elab.MustCtx.load MojoGrimoire.Elab.MustCtx.laterUses MojoGrimoire.Elab.MustCtx.op MojoGrimoire.Elab.MustCtx.keeps MojoGrimoire.Elab.MustCtx.held MojoGrimoire.Elab.MustCtx.backs
*Theorem.* The slots that an operand uses directly, those read when
its value is loaded, those kept until the load, those that a
subscript read late passed `mut` reads and those that its store reads
again are independent of future writes.
:::

:::readable MojoGrimoire.Elab.MustCtx.inTurn MojoGrimoire.Elab.MustCtx.plain MojoGrimoire.Elab.MustCtx.valueOf MojoGrimoire.Elab.MustCtx.elements MojoGrimoire.Elab.MustCtx.expr MojoGrimoire.Elab.MustCtx.ops MojoGrimoire.Elab.MustCtx.late MojoGrimoire.Elab.MustCtx.wrapped MojoGrimoire.Elab.MustCtx.placeSum MojoGrimoire.Elab.MustCtx.place MojoGrimoire.Elab.MustCtx.lateIndices
*Theorem.* An expression destroys exactly the same values at the same
points under either account of future writes, which changes none of the
literals built in their turn. This holds for operands
read late and for places, including each index’s temporaries and the summaries of uses, transfers and drops,
and for what the indices of an assigned element read after its value.
The same holds for any fixed schedule of releases after copies, and for
the releases due before each getter of a literal.
:::

:::readable MojoGrimoire.Elab.MustCtx.printArgs MojoGrimoire.Elab.MustCtx.ret
*Theorem.* The explicit arguments of `print` and the value of a
`return` are unchanged when only the future writes change.
:::

:::readable MojoGrimoire.Elab.MustCtx.borrow MojoGrimoire.Elab.MustCtx.borrowed MojoGrimoire.Elab.MustCtx.build MojoGrimoire.Elab.MustCtx.built MojoGrimoire.Elab.MustCtx.assign
*Theorem.* The places borrowed by a call and the construction of a
value in place are independent of future writes. The assignment as a
whole has the same explicit statements whenever both accounts of the
future writes leave the same parts in the variable.
:::

```pins
MojoGrimoire.Elab.MustCtx.consumed 841695803335027375

MojoGrimoire.Elab.MustCtx.list 14363372785744315399

MojoGrimoire.Elab.MustCtx.index 15415221904008219465

MojoGrimoire.Elab.MustCtx.transferred 14295904944279443736

MojoGrimoire.Elab.MustCtx.moved 3461229991536122365

MojoGrimoire.Elab.MustCtx.direct 10865019551936009968

MojoGrimoire.Elab.MustCtx.args 1997593098994021896

MojoGrimoire.Elab.MustCtx.places 12133764066114899308

MojoGrimoire.Elab.MustCtx.load 11157512131646756237

MojoGrimoire.Elab.MustCtx.op 5257033566746612318

MojoGrimoire.Elab.MustCtx.expr 4850923868334065905

MojoGrimoire.Elab.MustCtx.ops 14974739543066962420

MojoGrimoire.Elab.MustCtx.late 4801487277036273671

MojoGrimoire.Elab.MustCtx.placeSum 10098361242889699251

MojoGrimoire.Elab.MustCtx.place 17411202901115072708

MojoGrimoire.Elab.MustCtx.printArgs 12855010645985609512

MojoGrimoire.Elab.MustCtx.ret 17745078787875463649

MojoGrimoire.Elab.MustCtx.borrow 2770581075508809583

MojoGrimoire.Elab.MustCtx.borrowed 7553250867726553035

MojoGrimoire.Elab.MustCtx.build 2260272958374256670

MojoGrimoire.Elab.MustCtx.assign 6518896307060995908

MojoGrimoire.Elab.MustCtx.inTurn 7560425226488522019

MojoGrimoire.Elab.MustCtx.plain 7038874807725322906

MojoGrimoire.Elab.MustCtx.valueOf 7085637418047749969

MojoGrimoire.Elab.MustCtx.elements 966905518043050692

MojoGrimoire.Elab.MustCtx.laterUses 1846579051238938623

MojoGrimoire.Elab.MustCtx.keeps 16075516671376665513

MojoGrimoire.Elab.MustCtx.lateIndices 13742986139449189558

MojoGrimoire.Elab.MustCtx.wrapped 2457901198469105274

MojoGrimoire.Elab.MustCtx.held 12601006693106113327

MojoGrimoire.Elab.MustCtx.backs 16223439008334394186

MojoGrimoire.Elab.MustCtx.built 866005954691863246
```
