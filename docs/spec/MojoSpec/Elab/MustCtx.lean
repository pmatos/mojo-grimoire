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

:::readable MojoGrimoire.Elab.MustCtx.inTurn MojoGrimoire.Elab.MustCtx.plain MojoGrimoire.Elab.MustCtx.valueOf MojoGrimoire.Elab.MustCtx.stored MojoGrimoire.Elab.MustCtx.elements MojoGrimoire.Elab.MustCtx.expr MojoGrimoire.Elab.MustCtx.ops MojoGrimoire.Elab.MustCtx.late MojoGrimoire.Elab.MustCtx.wrapped MojoGrimoire.Elab.MustCtx.placeSum MojoGrimoire.Elab.MustCtx.place MojoGrimoire.Elab.MustCtx.lateIndices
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
MojoGrimoire.Elab.MustCtx.consumed 10061657860637984002

MojoGrimoire.Elab.MustCtx.list 12659668394539077336

MojoGrimoire.Elab.MustCtx.index 13333242646346450710

MojoGrimoire.Elab.MustCtx.transferred 4393789960086390757

MojoGrimoire.Elab.MustCtx.moved 15174236694092663189

MojoGrimoire.Elab.MustCtx.direct 4897993521225381523

MojoGrimoire.Elab.MustCtx.args 12786789556693138181

MojoGrimoire.Elab.MustCtx.places 16775738113189640137

MojoGrimoire.Elab.MustCtx.load 2433730066765091725

MojoGrimoire.Elab.MustCtx.op 16678690252979617834

MojoGrimoire.Elab.MustCtx.expr 7016174102967965338

MojoGrimoire.Elab.MustCtx.ops 13260822936462430483

MojoGrimoire.Elab.MustCtx.late 1727575846728608708

MojoGrimoire.Elab.MustCtx.placeSum 7318128184313030170

MojoGrimoire.Elab.MustCtx.place 12145671749667422565

MojoGrimoire.Elab.MustCtx.printArgs 8868552128321417545

MojoGrimoire.Elab.MustCtx.ret 9097560797068756502

MojoGrimoire.Elab.MustCtx.borrow 12051861870884347170

MojoGrimoire.Elab.MustCtx.borrowed 15197223752577953831

MojoGrimoire.Elab.MustCtx.build 15393922416199839779

MojoGrimoire.Elab.MustCtx.assign 15426485983172824609

MojoGrimoire.Elab.MustCtx.inTurn 1016071071404034063

MojoGrimoire.Elab.MustCtx.plain 12551912396884432057

MojoGrimoire.Elab.MustCtx.valueOf 6499417297878784970

MojoGrimoire.Elab.MustCtx.elements 11608414279457763390

MojoGrimoire.Elab.MustCtx.laterUses 2483638216310688730

MojoGrimoire.Elab.MustCtx.keeps 9647531394494964860

MojoGrimoire.Elab.MustCtx.lateIndices 6150945852656129915

MojoGrimoire.Elab.MustCtx.wrapped 8621023382961479870

MojoGrimoire.Elab.MustCtx.held 5357978194782440047

MojoGrimoire.Elab.MustCtx.backs 13258256898733359358

MojoGrimoire.Elab.MustCtx.built 15464661240763970989
```
