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

:::readable MojoGrimoire.Elab.operandReads MojoGrimoire.Elab.operandsReads MojoGrimoire.Elab.opPlaces MojoGrimoire.Elab.stmtOps MojoGrimoire.Elab.readRank
*Definition: the places an operation reads.* The operation at the top
of an expression reads its operands in order: a call's arguments, a
method call's receiver and then its arguments, and the two sides of an
operator. An operand that is a place is read there, and so is each place
that the arguments of a call that returns a reference read: in
`f(g(x.b), x.a)`, with `g` returning a reference, `x.b` is read before
`x.a`. A value that a nested operation makes reads nothing there: that
operation reads its own operands, and what dies once it is done dies in
its own order. A statement reads the places of the operation at its top.
The rank of a slot is the position of the first place read that holds it.
:::

:::readable MojoGrimoire.Elab.Refs MojoGrimoire.Elab.Refs.resolve MojoGrimoire.Elab.Refs.target MojoGrimoire.Elab.Refs.bind MojoGrimoire.Elab.Reads MojoGrimoire.Elab.Reads.resolve MojoGrimoire.Elab.Reads.resolve_nil MojoGrimoire.Elab.Reads.bind
*Definition: places read through a reference.* Each reference in scope
points into the places its expression reads, those read through an
earlier reference among them; one bound in a block is in scope in the
rest of the block, and replaces an earlier one of its name. A place read through a
reference is read as the places it points into, so that
`ref r = x.a` followed by `print(r.id, x.b.id)` reads `x.a` before
`x.b`. A reference bound to a place itself, with no subscript on the way,
`ref r = x` or `ref r = x.a`, is its target: a place read through it is
that place with the rest of the path, so that `ref r = x` followed by
`print(r.b.id, r.a.id)` reads `x.b` before `x.a`.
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

MojoGrimoire.Elab.keptParts 9448967027727715138

MojoGrimoire.Elab.keptParts_nil 8795883295517058344

MojoGrimoire.Elab.dyingSlots 13073746096102289463

MojoGrimoire.Elab.ownedSlots 16212873251602986989

MojoGrimoire.Elab.opPlaces 11967629733378933988

MojoGrimoire.Elab.stmtOps 1962874386184630549

MojoGrimoire.Elab.readRank 5995714170468072917

MojoGrimoire.Elab.sameDying 2837929186048654751

MojoGrimoire.Elab.insertRead 4531272809547625557

MojoGrimoire.Elab.readOrder 8309113062641069111

MojoGrimoire.Elab.dropOf 11760405673191342716

MojoGrimoire.Elab.readPlace 22913938687414385

MojoGrimoire.Elab.readExpr 8516680861537299654

MojoGrimoire.Elab.readExprs 822670047240992828

MojoGrimoire.Elab.readStmt 3953501397101051694

MojoGrimoire.Elab.readBlock 2775326375387469162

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

MojoGrimoire.Elab.operandReads 17644150479993505348

MojoGrimoire.Elab.operandsReads 12011808968132651364

MojoGrimoire.Elab.Refs.bind 14212487749006154631

MojoGrimoire.Elab.Reads.bind 3805634417326829654

MojoGrimoire.Elab.Reads 1986774971810595661

MojoGrimoire.Elab.Reads.resolve 7068522415331664874

MojoGrimoire.Elab.Reads.resolve_nil 11917967499609471297

MojoGrimoire.Elab.Refs 10768208066647969931

MojoGrimoire.Elab.Refs.resolve 11261078910997897101

MojoGrimoire.Elab.Refs.target 11296043280125045508
```
