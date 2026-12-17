import VersoManual
import MojoGrimoire.Elab.Dying
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Dying`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parameters that die field by field: readable blocks" =>

:::moduleDocs
:::

A method that takes `deinit self`, or a `deinit` argument of type `Self`,
consumes that value. Mojo destroys it field by field, as it destroys the
`self` of a `__deinit__`: each field still held dies after its own last
use, a field moved out is not destroyed, and the struct's own `__deinit__`
never runs.

:::readable MojoGrimoire.Elab.firstFields MojoGrimoire.Elab.dyingFields MojoGrimoire.Elab.dyingParams MojoGrimoire.Elab.keptParts MojoGrimoire.Elab.keptParts_nil
*Definition: parameters that die field by field.* A `deinit` parameter
whose type is a struct the program declares dies field by field, each
field of its struct a slot of its own, each name once. An assigned part
of such a parameter that is a whole field is not a part of its own: the
field is already a slot. A part below a field, `x.a.b`, is a part of its
own, below the field's slot, so its old value dies at its own last use.
:::

:::readable MojoGrimoire.Elab.dyingSlots MojoGrimoire.Elab.ownedSlots
*Definition: the slots a function owns.* A function owns its `var` and
`mut` parameters whole, and the fields of each `deinit` parameter whose
values are dropped. When several die at once, the parameters die the last
first, and the fields of one parameter in the order of the struct's
fields.
:::

:::readable MojoGrimoire.Elab.Reads MojoGrimoire.Elab.boundOperand MojoGrimoire.Elab.Reads.bind
*Definition: the origins in scope.* A declaration applies to the rest of
its own block. The types in scope determine which function or method a
call names. Its declared origins determine the places into which a
returned reference can point. Drops around a binding leave those places
and the type of the reference unchanged.
:::

:::readable MojoGrimoire.Elab.originOrder MojoGrimoire.Elab.operandReads MojoGrimoire.Elab.operandsReads MojoGrimoire.Elab.opPlaces MojoGrimoire.Elab.lateReads MojoGrimoire.Elab.assignOps MojoGrimoire.Elab.stmtOps MojoGrimoire.Elab.readRank
*Definition: the places an operation reads.* An operation reads its
operands in order. A call through a value reads its callee first. A method reads its receiver before its arguments when the receiver is evaluated.
A nested operation that produces a value reads its operands itself.
A statement reads the places of the operation at its top. An assignment to
an element of an $`\mathsf{Int}` reads three things in turn: what that
operation uses, what the index reads, and what the store reads of the value,
which is a place or what a returned reference may point into. So
`self.k[self.u.n] = self.w.n` reads `self.u` before `self.w`. A slot's rank
is the first position at which one of those places overlaps it.

A read through a reference reads its possible origins together, in the
position of that operand. For fields of one parameter the shortest
paths come first. Paths with the same number of fields follow the
lexicographic order of their field names, starting at the parameter.
For example, a reference returned with origins `self.a.x` and `self.b`
reads `self.b` first. With origins `self.z` and `self.b` it also reads
`self.b` first, even if `z` was declared first. This order applies
whether the caller binds the reference to a name or passes it directly
to another operation.

Separate operands keep their own positions. With `ref r = self`,
`print(r.z.id, r.b.id)` reads `self.z` before `self.b`.
:::

:::readable MojoGrimoire.Elab.sameDying MojoGrimoire.Elab.insertRead MojoGrimoire.Elab.readOrder MojoGrimoire.Elab.dropOf
*Definition: read order.* Two fields of the same parameter that dies
field by field, and that die at one operation, die in the order that the
operation reads them, the first read first. The fields it does not read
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

:::readable MojoGrimoire.Elab.dyingSlots_nil MojoGrimoire.Elab.dyingParams_nil MojoGrimoire.Elab.ownedSlots_eq
*Theorem: no parameter dies field by field.* Without a `deinit`
parameter, no parameter dies field by field, and the slots a function owns
are its `var` and `mut` parameters, the last first.
:::

:::readable MojoGrimoire.Elab.firstFields_nodup MojoGrimoire.Elab.mem_firstFields MojoGrimoire.Elab.root_of_ownedSlot MojoGrimoire.Elab.paramOwned_nodup MojoGrimoire.Elab.ownedSlots_nodup MojoGrimoire.Elab.mem_ownedSlots
*Theorem: the owned slots are distinct.* When the parameters' names are
distinct, so are the slots a function owns. Each is a whole `var` or
`mut` parameter whose value is dropped, or a field of the struct of a
`deinit` parameter.
:::

:::readable MojoGrimoire.Elab.insertRead_none MojoGrimoire.Elab.readBlock_plain MojoGrimoire.Elab.readBlock_drops MojoGrimoire.Elab.readBlock_drops_passes
*Theorem: drops at the start of a block keep their order.* A block of
drops and `pass` statements reads nothing, so its drops keep their order.
:::

```pins
MojoGrimoire.Elab.firstFields 10297146945040103756

MojoGrimoire.Elab.dyingFields 13350742822867735510

MojoGrimoire.Elab.dyingParams 14649420550542351685

MojoGrimoire.Elab.keptParts 9448967027727715138

MojoGrimoire.Elab.keptParts_nil 8795883295517058344

MojoGrimoire.Elab.dyingSlots 13073746096102289463

MojoGrimoire.Elab.ownedSlots 16212873251602986989

MojoGrimoire.Elab.boundOperand 16319946180627298869

MojoGrimoire.Elab.originOrder 13327324023060144194

MojoGrimoire.Elab.opPlaces 16181099808956485851

MojoGrimoire.Elab.stmtOps 10365777229683653623

MojoGrimoire.Elab.lateReads 8560826258782111466

MojoGrimoire.Elab.assignOps 6263267961382293557

MojoGrimoire.Elab.readRank 5995714170468072917

MojoGrimoire.Elab.sameDying 2837929186048654751

MojoGrimoire.Elab.insertRead 4531272809547625557

MojoGrimoire.Elab.readOrder 8309113062641069111

MojoGrimoire.Elab.dropOf 11760405673191342716

MojoGrimoire.Elab.readPlace 17744649449498687838

MojoGrimoire.Elab.readExpr 17227610135257198204

MojoGrimoire.Elab.readExprs 822670047240992828

MojoGrimoire.Elab.readStmt 3953501397101051694

MojoGrimoire.Elab.readBlock 13221940453328536065

MojoGrimoire.Elab.dyingSlots_nil 7167580682452410182

MojoGrimoire.Elab.dyingParams_nil 8244521148954839914

MojoGrimoire.Elab.ownedSlots_eq 4288679667294679301

MojoGrimoire.Elab.firstFields_nodup 16561532292336936137

MojoGrimoire.Elab.mem_firstFields 14217381137772212854

MojoGrimoire.Elab.root_of_ownedSlot 1714873266754432088

MojoGrimoire.Elab.paramOwned_nodup 12192691978258037766

MojoGrimoire.Elab.ownedSlots_nodup 2385806788247338844

MojoGrimoire.Elab.mem_ownedSlots 9963969040889955175

MojoGrimoire.Elab.insertRead_none 11629379244969335993

MojoGrimoire.Elab.readBlock_plain 12091424309314399624

MojoGrimoire.Elab.readBlock_drops 11638637189593636208

MojoGrimoire.Elab.readBlock_drops_passes 372823537875034498

MojoGrimoire.Elab.operandReads 4514053110193019384

MojoGrimoire.Elab.operandsReads 15015938402266796280

MojoGrimoire.Elab.Reads.bind 8784547492503916543

MojoGrimoire.Elab.Reads 10069846558736983217
```
