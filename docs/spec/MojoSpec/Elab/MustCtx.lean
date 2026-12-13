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

:::readable MojoGrimoire.Elab.MustCtx.direct MojoGrimoire.Elab.MustCtx.args MojoGrimoire.Elab.MustCtx.places MojoGrimoire.Elab.MustCtx.load MojoGrimoire.Elab.MustCtx.op
*Theorem.* The slots that an operand uses directly, those read when
its value is loaded and those kept until the load are independent of
future writes.
:::

:::readable MojoGrimoire.Elab.MustCtx.expr MojoGrimoire.Elab.MustCtx.ops MojoGrimoire.Elab.MustCtx.late MojoGrimoire.Elab.MustCtx.placeSum MojoGrimoire.Elab.MustCtx.place
*Theorem.* An expression destroys exactly the same values at the same
points under either account of future writes. This holds for operands
read late and for places, including each index’s temporaries and the summaries of uses, transfers and drops.
The same holds for any fixed schedule of releases after copies.
:::

:::readable MojoGrimoire.Elab.MustCtx.printArgs MojoGrimoire.Elab.MustCtx.ret
*Theorem.* The explicit arguments of `print` and the value of a
`return` are unchanged when only the future writes change.
:::

:::readable MojoGrimoire.Elab.MustCtx.borrow MojoGrimoire.Elab.MustCtx.borrowed MojoGrimoire.Elab.MustCtx.build MojoGrimoire.Elab.MustCtx.assign
*Theorem.* The places borrowed by a call and the construction of a
value in place are independent of future writes. The assignment as a
whole has the same explicit statements whenever both accounts of the
future writes leave the same parts in the variable.
:::

```pins
MojoGrimoire.Elab.MustCtx.consumed 17908860451201932149

MojoGrimoire.Elab.MustCtx.list 2647023170559868786

MojoGrimoire.Elab.MustCtx.index 6051161863988338585

MojoGrimoire.Elab.MustCtx.transferred 7921378088913828744

MojoGrimoire.Elab.MustCtx.moved 16665533360481248248

MojoGrimoire.Elab.MustCtx.direct 9314621808434097268

MojoGrimoire.Elab.MustCtx.args 9670355134222497785

MojoGrimoire.Elab.MustCtx.places 98070572714240792

MojoGrimoire.Elab.MustCtx.load 5077140698970401002

MojoGrimoire.Elab.MustCtx.op 15449051641780927020

MojoGrimoire.Elab.MustCtx.expr 766346703197903424

MojoGrimoire.Elab.MustCtx.ops 13072580150193736466

MojoGrimoire.Elab.MustCtx.late 11800689834837115166

MojoGrimoire.Elab.MustCtx.placeSum 10788422924158417761

MojoGrimoire.Elab.MustCtx.place 3523802372622324246

MojoGrimoire.Elab.MustCtx.printArgs 7732385088407479491

MojoGrimoire.Elab.MustCtx.ret 17452077093233495437

MojoGrimoire.Elab.MustCtx.borrow 7053267973594664183

MojoGrimoire.Elab.MustCtx.borrowed 7585582341872561716

MojoGrimoire.Elab.MustCtx.build 4794607619895859318

MojoGrimoire.Elab.MustCtx.assign 6215112227604205067
```
