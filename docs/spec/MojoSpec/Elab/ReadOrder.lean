import VersoManual
import MojoGrimoire.Elab.ReadOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.ReadOrder`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The order in which fields die: readable blocks" =>

:::moduleDocs
:::

Fields of one parameter that die at the same operation die in the order in
which the operation reads them.

:::readable MojoGrimoire.Elab.Reads MojoGrimoire.Elab.boundOperand MojoGrimoire.Elab.Reads.bind
*Definition: the origins in scope.* A declaration applies to the rest of
its own block. The types in scope determine which function or method a
call names. Its declared origins determine the places into which a
returned reference can point. Drops around a binding leave those places
and the type of the reference unchanged.
:::

:::readable MojoGrimoire.Elab.OriginStep MojoGrimoire.Elab.originSteps MojoGrimoire.Elab.compareOrigins MojoGrimoire.Elab.originOrder
*Definition: the order of origins.* A read through a reference reads its
possible origins together, in the position of that operand. Among fields of
one parameter, the last step that leads to each origin decides: the parameter
itself comes first, then an element of a list, then a field. Origins whose
last steps are of the same kind are ordered by the places that these steps
start from, in the same way, and then by the names of the fields. An element
of an array is no step of its own.

For example, a reference returned with origins `self.a.x` and `self.b`
reads `self.b` first. With origins `self.z` and `self.b` it also reads
`self.b` first, even if `z` was declared first. With origins `self.b` and
`self.ws[0]`, where `ws` is a list, it reads `self.ws` first, but with
`self.b` and `self.ds[0].w` it reads `self.b` first, since both end in a
field. This order applies whether the caller binds the reference to a name or
passes it directly to another operation.

Separate operands keep their own positions. With `ref r = self`,
`print(r.z.id, r.b.id)` reads `self.z` before `self.b`.
:::

:::readable MojoGrimoire.Elab.operandReads MojoGrimoire.Elab.operandsReads MojoGrimoire.Elab.lateReads MojoGrimoire.Elab.indexReads MojoGrimoire.Elab.valueIndexReads MojoGrimoire.Elab.operandsOf MojoGrimoire.Elab.opTurns MojoGrimoire.Elab.opPlaces MojoGrimoire.Elab.lastTurns MojoGrimoire.Elab.loadedPlaces MojoGrimoire.Elab.targetIndexReads MojoGrimoire.Elab.assignOps MojoGrimoire.Elab.stmtOps MojoGrimoire.Elab.readRank
*Definition: the places an operation reads.* An operation reads its
operands in order. A call through a value reads its callee first. A method reads its receiver before its arguments when the receiver is evaluated.
The indices in its operands are read before any of the operands is.
A nested operation that produces a value reads its operands itself.
A statement reads the places of the operation at its top. An assignment to a
target passed in registers, such as an $`\mathsf{Int}`, has six turns: what
the indices of the target read, what that operation uses, what the outermost
index into an $`\mathsf{Int}` in the target reads, what the store reads of
the value, which is a place or what a returned reference may point into, what
the other indices into an $`\mathsf{Int}` read, from the outside in, and the
target. The first turn leaves out the indices into an $`\mathsf{Int}`. A field that is read in
several turns counts in the last of them, and one that several operands load
before an operation runs counts in the last of those. What a returned
reference may point into is read after the operands, in the order of its
origins. So `self.k[self.u.n] = self.w.n`
reads `self.u` before `self.w`, and `self.d.k[self.d.u.n] = self.w.n` reads
`self.w` before `self.d`, which holds the target. A slot's rank
is the first position at which one of those places overlaps it.
:::

:::readable MojoGrimoire.Elab.sameDying MojoGrimoire.Elab.insertRead MojoGrimoire.Elab.readOrder MojoGrimoire.Elab.dropOf
*Definition: read order.* Two fields of the same parameter that dies
field by field, and that die at one operation, die in the order that the
operation reads them, by their rank. The fields it does not read
die after those it reads, in the order of the struct's fields, and a slot
of any other kind keeps its place.
:::

:::readable MojoGrimoire.Elab.readPlace MojoGrimoire.Elab.readExpr MojoGrimoire.Elab.readExprs MojoGrimoire.Elab.readStmt MojoGrimoire.Elab.readBlock
*Definition: fields in read order.* In a function with a parameter that
dies field by field, the fields that die at an operation die in the order
that it reads them: after a statement, those that die there; inside an
expression, those that die once its operation is done. Fields that die
where no operation reads them, at the start of the body or of a branch,
or after a loop, die in the order of the struct's fields. The same rules
apply to `self` in `__deinit__`.
:::

:::readable MojoGrimoire.Elab.insertRead_none MojoGrimoire.Elab.readBlock_plain MojoGrimoire.Elab.readBlock_drops MojoGrimoire.Elab.readBlock_drops_passes
*Theorem: drops at the start of a block keep their order.* A block of
drops and `pass` statements reads nothing, so its drops keep their order.
:::

```pins
MojoGrimoire.Elab.boundOperand 16319946180627298869

MojoGrimoire.Elab.originOrder 4351018330773681137

MojoGrimoire.Elab.opPlaces 10359675929142540197

MojoGrimoire.Elab.stmtOps 3773109076784686703

MojoGrimoire.Elab.lateReads 12015979795026676957

MojoGrimoire.Elab.assignOps 2685904778538042357

MojoGrimoire.Elab.readRank 5995714170468072917

MojoGrimoire.Elab.sameDying 1242432397677862252

MojoGrimoire.Elab.insertRead 4531272809547625557

MojoGrimoire.Elab.readOrder 8309113062641069111

MojoGrimoire.Elab.dropOf 11760405673191342716

MojoGrimoire.Elab.readPlace 17744649449498687838

MojoGrimoire.Elab.readExpr 12236746496965563748

MojoGrimoire.Elab.readExprs 822670047240992828

MojoGrimoire.Elab.readStmt 3953501397101051694

MojoGrimoire.Elab.readBlock 13221940453328536065

MojoGrimoire.Elab.insertRead_none 11629379244969335993

MojoGrimoire.Elab.readBlock_plain 12091424309314399624

MojoGrimoire.Elab.readBlock_drops 11638637189593636208

MojoGrimoire.Elab.readBlock_drops_passes 372823537875034498

MojoGrimoire.Elab.operandReads 4156166448393226939

MojoGrimoire.Elab.operandsReads 15015938402266796280

MojoGrimoire.Elab.Reads.bind 8784547492503916543

MojoGrimoire.Elab.Reads 10069846558736983217

MojoGrimoire.Elab.OriginStep 13585085015584802815

MojoGrimoire.Elab.originSteps 7721039689032541699

MojoGrimoire.Elab.compareOrigins 10605118461944660042

MojoGrimoire.Elab.indexReads 12467357111047062634

MojoGrimoire.Elab.valueIndexReads 12752732313034598697

MojoGrimoire.Elab.operandsOf 1317699165910466302

MojoGrimoire.Elab.opTurns 13069899507315291121

MojoGrimoire.Elab.lastTurns 8726391073101560014

MojoGrimoire.Elab.loadedPlaces 16591113021235161301

MojoGrimoire.Elab.targetIndexReads 3990719266225224799
```
