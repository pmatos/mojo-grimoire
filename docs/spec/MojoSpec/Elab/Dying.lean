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
of such a parameter is not a part of its own: the field it lies in is
already a slot.
:::

:::readable MojoGrimoire.Elab.dyingSlots MojoGrimoire.Elab.ownedSlots
*Definition: the slots a function owns.* A function owns its `var` and
`mut` parameters whole, and the fields of each `deinit` parameter whose
values are dropped. When several die at once, the parameters die the last
first, and the fields of one parameter in the order of the struct's
fields.
:::

:::readable MojoGrimoire.Elab.operandPlace MojoGrimoire.Elab.opPlaces MojoGrimoire.Elab.stmtOps MojoGrimoire.Elab.readRank
*Definition: the operands an operation reads.* The operation at the top
of an expression reads its operands in order: a call's arguments, a
method call's receiver and then its arguments, and the two sides of an
operator; a statement reads the operands of the operation at its top.
The rank of a slot is the place of the first operand that reads it.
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
or after a loop, die in the order of the struct's fields. The fields of
the `self` of a `__deinit__` die in the order of the struct's fields.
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

MojoGrimoire.Elab.dyingFields 16654269155891591764

MojoGrimoire.Elab.dyingParams 18125730725148781916

MojoGrimoire.Elab.keptParts 12276302346019683458

MojoGrimoire.Elab.keptParts_nil 8795883295517058344

MojoGrimoire.Elab.dyingSlots 13073746096102289463

MojoGrimoire.Elab.ownedSlots 16212873251602986989

MojoGrimoire.Elab.operandPlace 10435722448227779399

MojoGrimoire.Elab.opPlaces 2826803394768078327

MojoGrimoire.Elab.stmtOps 18270818028084129204

MojoGrimoire.Elab.readRank 5995714170468072917

MojoGrimoire.Elab.sameDying 2837929186048654751

MojoGrimoire.Elab.insertRead 4531272809547625557

MojoGrimoire.Elab.readOrder 8309113062641069111

MojoGrimoire.Elab.dropOf 9242056391639660876

MojoGrimoire.Elab.readPlace 9958749742365090353

MojoGrimoire.Elab.readExpr 3249611188659246242

MojoGrimoire.Elab.readExprs 4649367661516918945

MojoGrimoire.Elab.readStmt 17206849446940040453

MojoGrimoire.Elab.readBlock 6801352415019212759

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

MojoGrimoire.Elab.readBlock_plain 16487045224817313324

MojoGrimoire.Elab.readBlock_drops 13803341245787855245

MojoGrimoire.Elab.readBlock_drops_passes 14812603538924291259
```
