import VersoManual
import MojoGrimoire.Elab.BlockPass
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.BlockPass`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "One pass over a body: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.elabIfWith_must MojoGrimoire.Elab.flatWrites MojoGrimoire.Elab.Alike.yesArm MojoGrimoire.Elab.Alike.noArm
*Theorem.* A statement without a block needs to know only which of its proper
parts stay with their variable. The ends of an `if` do not depend on the
writes after it, and the scopes of its blocks are alike with its own.
:::

:::readable MojoGrimoire.Elab.passStmt MojoGrimoire.Elab.passBlock
*Definition: one pass over a body.* A statement and a block are made explicit as
`elabStmtTree` and `elabBlockTree` do, but each statement reads what
is assigned after it from the answers found for the whole body.
:::

:::readable MojoGrimoire.Elab.passVisit_eq MojoGrimoire.Elab.passWalk_eq MojoGrimoire.Elab.passStmt_eq MojoGrimoire.Elab.passBlock_eq MojoGrimoire.Elab.elabBlockPass MojoGrimoire.Elab.elabBlockTree_eq_pass
*Theorem: the pass changes nothing.* With the answers for a body, the pass gives
the explicit statements and the slots live on entry that `elabBlockTree`
gives, in the same order, for straight-line blocks, branches and loops
alike. Agreement on proper parts suffices for the questions inherited
by a child block. The assigned paths prepared on entry stay valid
through every binding and in every child. This gives the same result
as direct selection for a standalone statement. The ordered list of all the writes of the block
remains available on demand.
:::

```pins
MojoGrimoire.Elab.elabIfWith_must 12551797745847203711

MojoGrimoire.Elab.flatWrites 4815825038474943925

MojoGrimoire.Elab.Alike.yesArm 11965740097815007776

MojoGrimoire.Elab.Alike.noArm 5748344053149224775

MojoGrimoire.Elab.passStmt 279862343192186919

MojoGrimoire.Elab.passBlock 11941846830678675864

MojoGrimoire.Elab.passStmt_eq 3498417904004819364

MojoGrimoire.Elab.passBlock_eq 2814389281551351886

MojoGrimoire.Elab.elabBlockPass 5551241314238319187

MojoGrimoire.Elab.elabBlockTree_eq_pass 13660133386722254997

MojoGrimoire.Elab.passVisit_eq 5689991039008827851

MojoGrimoire.Elab.passWalk_eq 1465603093033710628
```
