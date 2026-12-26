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

:::readable MojoGrimoire.Elab.MustCtx.direct MojoGrimoire.Elab.MustCtx.args MojoGrimoire.Elab.MustCtx.compared MojoGrimoire.Elab.MustCtx.called MojoGrimoire.Elab.MustCtx.places MojoGrimoire.Elab.MustCtx.load MojoGrimoire.Elab.MustCtx.laterUses MojoGrimoire.Elab.MustCtx.op MojoGrimoire.Elab.MustCtx.keeps MojoGrimoire.Elab.MustCtx.held MojoGrimoire.Elab.MustCtx.backs
*Theorem.* The slots that an operand uses directly, those that the arguments
of a comparison or a method of a pointer use, those read when
its value is loaded, those kept until the load, those that a
subscript read late passed `mut` reads and those that its store reads
again are independent of future writes.
:::

:::readable MojoGrimoire.Elab.MustCtx.inTurn MojoGrimoire.Elab.MustCtx.plain MojoGrimoire.Elab.MustCtx.valueOf MojoGrimoire.Elab.MustCtx.stored MojoGrimoire.Elab.MustCtx.bound MojoGrimoire.Elab.MustCtx.elements MojoGrimoire.Elab.MustCtx.expr MojoGrimoire.Elab.MustCtx.ops MojoGrimoire.Elab.MustCtx.late MojoGrimoire.Elab.MustCtx.wrapped MojoGrimoire.Elab.MustCtx.placeSum MojoGrimoire.Elab.MustCtx.place MojoGrimoire.Elab.MustCtx.lateIndices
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
MojoGrimoire.Elab.MustCtx.consumed 313577867533529988

MojoGrimoire.Elab.MustCtx.list 10337431022655363504

MojoGrimoire.Elab.MustCtx.index 5212712418279088735

MojoGrimoire.Elab.MustCtx.transferred 14647340182424005220

MojoGrimoire.Elab.MustCtx.moved 17150053116109484533

MojoGrimoire.Elab.MustCtx.direct 15489920121876148349

MojoGrimoire.Elab.MustCtx.args 17376759094161584834

MojoGrimoire.Elab.MustCtx.places 12352113388570883352

MojoGrimoire.Elab.MustCtx.load 11741683216042749075

MojoGrimoire.Elab.MustCtx.op 6345153160519322600

MojoGrimoire.Elab.MustCtx.expr 1961405859139891453

MojoGrimoire.Elab.MustCtx.ops 15441220515804659903

MojoGrimoire.Elab.MustCtx.late 960712892426696263

MojoGrimoire.Elab.MustCtx.placeSum 13564988563146238829

MojoGrimoire.Elab.MustCtx.place 1107843049703043016

MojoGrimoire.Elab.MustCtx.printArgs 12472471953443914678

MojoGrimoire.Elab.MustCtx.ret 2598596111991694926

MojoGrimoire.Elab.MustCtx.borrow 5109168854924340338

MojoGrimoire.Elab.MustCtx.borrowed 253225536268454258

MojoGrimoire.Elab.MustCtx.build 7992689175790681944

MojoGrimoire.Elab.MustCtx.assign 16728004294728422508

MojoGrimoire.Elab.MustCtx.inTurn 4012654507525562212

MojoGrimoire.Elab.MustCtx.plain 12818318803803803169

MojoGrimoire.Elab.MustCtx.valueOf 7267839778427584603

MojoGrimoire.Elab.MustCtx.elements 7216413164527885784

MojoGrimoire.Elab.MustCtx.laterUses 14511892344880695134

MojoGrimoire.Elab.MustCtx.keeps 8273178407504938266

MojoGrimoire.Elab.MustCtx.lateIndices 8897710353625783980

MojoGrimoire.Elab.MustCtx.wrapped 6092564794286451683

MojoGrimoire.Elab.MustCtx.held 17560063935084364621

MojoGrimoire.Elab.MustCtx.backs 17082194040405992436

MojoGrimoire.Elab.MustCtx.built 11590698271023422634

MojoGrimoire.Elab.MustCtx.stored 4082051404684550997

MojoGrimoire.Elab.MustCtx.bound 16304795498779072636

MojoGrimoire.Elab.MustCtx.compared 7599447014909290123

MojoGrimoire.Elab.MustCtx.called 5856900775085905295
```
