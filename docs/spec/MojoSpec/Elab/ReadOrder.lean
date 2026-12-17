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

:::readable MojoGrimoire.Elab.Reads MojoGrimoire.Elab.bindTurns MojoGrimoire.Elab.Reads.bind
*Definition: the origins in scope.* A declaration applies to the rest of
its own block. The types in scope determine which function or method a
call names. Its declared origins determine the places into which a
returned reference can point. Drops around a binding leave those places
and the type of the reference unchanged. A binding with `ref` reads only what
locates its place, or what its call reads, and each later statement in its
scope reads those places again, before its own turns.
:::

:::readable MojoGrimoire.Elab.compareOrigins MojoGrimoire.Elab.knownPlace MojoGrimoire.Elab.originOrder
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
passes it directly to another operation. The steps are those that the program
writes: if `whole(ref self) -> ref [self] V` returns `self.v`, the origin
`self.whole().w` ends in the field `w`, so it comes after `self.b`.

Separate operands keep their own positions. With `ref r = self`,
`print(r.z.id, r.b.id)` reads `self.z` before `self.b`.
:::

:::readable MojoGrimoire.Elab.operandReads MojoGrimoire.Elab.operandsReads MojoGrimoire.Elab.bareIndex MojoGrimoire.Elab.lateTurns MojoGrimoire.Elab.indexReads MojoGrimoire.Elab.valueIndexReads MojoGrimoire.Elab.argIndexReads MojoGrimoire.Elab.shortCircuits MojoGrimoire.Elab.operandsOf MojoGrimoire.Elab.loadTurns MojoGrimoire.Elab.opTurns MojoGrimoire.Elab.opPlaces
*Definition: the places an operation reads.* An operation reads in turns:

1. what is read to evaluate its operands, such as the indices in them, from
   the inside out, and the place that an explicit copy such as `a.copy()`
   copies,
2. the operands that it takes by value, one after the other, in the order in
   which it loads them,
3. the operands that it takes by reference, all together, in their order, and
4. what a reference that it returns may point into, in the order of its
   origins.

A field that is read in several turns counts in the last of them. A read of
the whole parameter reads each of its fields: in `self.at(self.b.n)`, the
index reads `self.b`, but the call reads all of `self` later. So
`f(self.ws[self.b.n], self.b)`, where `f` takes both by reference, reads
`self.ws` before `self.b`: the index reads `self.b` too, but the call reads
it later. With `self.a` in place of the second operand, `self.b` comes
first.

A call through a value reads its callee first, and a method its receiver,
when the receiver is evaluated. A call then makes its copies and builds its
literals before it reads its plain places. So `f(self.a.n, self.b)`, where
the second parameter is a `var` one, reads `self.b` before `self.a`, and
`xs.insert(i, v)` reads `v` before `i`. A list literal reads its elements in
their order, except subscripts that are read late, those of a struct that
declares `__setitem__` too, whose `__getitem__` returns a reference: it reads
what these point into after the other elements. So `[self.q[0], self.a.n]`
reads `self.a` before `self.q`. The operands of `and` and `or` destroy what
they read themselves.

An index that is a subscript read late reads the operands of its
`__getitem__`, in the turns above, before what it points into. So
`self.k[self.t[self.a.n]] = 5`, where `self.k` is an $`\mathsf{Int}`, reads
`self.a` before `self.t`.
:::

:::readable MojoGrimoire.Elab.targetIndexReads MojoGrimoire.Elab.assignOps MojoGrimoire.Elab.stmtOps MojoGrimoire.Elab.lastRead MojoGrimoire.Elab.readRank
*Definition: the places a statement reads.* A statement reads the places of
the operation at its top. An assignment has six turns: what the indices of
the target read, what the operation of the value reads, in its own turns,
what the outermost index into an $`\mathsf{Int}` in the target reads, what
the store reads of the value, which is a place or what a returned reference
may point into, what the other indices into an $`\mathsf{Int}` read, from
the outside in, and the target. The first turn leaves out the indices into an
$`\mathsf{Int}`. A field that is read in several turns counts in the last.
So `self.k[self.u.n] = self.w.n` reads `self.u` before `self.w`, and
`self.d.k[self.d.u.n] = self.w.n` reads `self.w` before `self.d`, which holds
the target.

A value that is not passed in registers, such as most structs, is copied from
its place to the target by one call. So the store reads the value and the
target in one turn, in that order: `self.d.w = self.ws[0]` reads `self.ws`
before `self.d`. A call that returns such a value builds it in the target,
so its last turn reads the target too.

A slot's rank is its position in the last turn with a place that overlaps it,
and there the first such place counts. Two parts of one field that die apart,
such as `self.d.w` and `self.d.u`, have a rank each.
:::

:::readable MojoGrimoire.Elab.sameDying MojoGrimoire.Elab.insertRead MojoGrimoire.Elab.readOrder MojoGrimoire.Elab.Reads.within MojoGrimoire.Elab.loadOrder MojoGrimoire.Elab.dropOf
*Definition: read order.* Two fields of the same parameter that dies
field by field, and that die at one operation, die in the order that the
operation reads them, by their rank. The fields it does not read
die after those it reads, in the order of the struct's fields, and a slot
of any other kind keeps its place.

Two kinds of slot that an operation drops before it runs are not its own
reads. A literal or a late getter first destroys the originals of the copies
made before it, in the order in which the operation around it reads them,
after what the references in scope read, as every statement reads them first.
The old value of an element that the operation builds its result into dies
last.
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
MojoGrimoire.Elab.originOrder 17378047027078290283

MojoGrimoire.Elab.opPlaces 15792581707881666654

MojoGrimoire.Elab.stmtOps 12593462450092151292

MojoGrimoire.Elab.assignOps 18288635818824349103

MojoGrimoire.Elab.readRank 3817662166371591492

MojoGrimoire.Elab.sameDying 2837929186048654751

MojoGrimoire.Elab.insertRead 14100637892560059590

MojoGrimoire.Elab.readOrder 2665761824457807567

MojoGrimoire.Elab.dropOf 11760405673191342716

MojoGrimoire.Elab.readPlace 17744649449498687838

MojoGrimoire.Elab.readExpr 1659835976840730919

MojoGrimoire.Elab.readExprs 822670047240992828

MojoGrimoire.Elab.readStmt 7473532051618537439

MojoGrimoire.Elab.readBlock 4523906102374936587

MojoGrimoire.Elab.insertRead_none 17331231983800870152

MojoGrimoire.Elab.readBlock_plain 14379807411645041223

MojoGrimoire.Elab.readBlock_drops 12385181695099701070

MojoGrimoire.Elab.readBlock_drops_passes 9607608096600275818

MojoGrimoire.Elab.operandReads 10853718197818539198

MojoGrimoire.Elab.operandsReads 15015938402266796280

MojoGrimoire.Elab.Reads.bind 629832627708326163

MojoGrimoire.Elab.Reads 17159724208904124271

MojoGrimoire.Elab.compareOrigins 10605118461944660042

MojoGrimoire.Elab.indexReads 1620728514520206091

MojoGrimoire.Elab.valueIndexReads 14453632853456779723

MojoGrimoire.Elab.operandsOf 2495971989943252768

MojoGrimoire.Elab.opTurns 8274290754963329743

MojoGrimoire.Elab.targetIndexReads 14834903108476923244

MojoGrimoire.Elab.argIndexReads 15140583744154343154

MojoGrimoire.Elab.shortCircuits 3718395286589517752

MojoGrimoire.Elab.lastRead 7670641419483827663

MojoGrimoire.Elab.knownPlace 8295427021359087804

MojoGrimoire.Elab.bareIndex 4180848361363531840

MojoGrimoire.Elab.lateTurns 12697806126013883138

MojoGrimoire.Elab.loadTurns 1312341004511797058

MojoGrimoire.Elab.bindTurns 4433360768263437393

MojoGrimoire.Elab.Reads.within 11206918086317938203

MojoGrimoire.Elab.loadOrder 8278706564579152303
```
