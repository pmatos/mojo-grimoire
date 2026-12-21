import VersoManual
import MojoGrimoire.Elab.Mark
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Mark`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Elements of an Int read late: readable blocks" =>

:::moduleDocs
:::

`Int` is `SIMD[DType.int, 1]`, which declares `__getitem__` and
`__setitem__`, so its element `n[i]` is a subscript read late wherever it
is an operand of an operation. Its base is located and the calls in its
index run in their turn; its getter reads the places in the index, calls
the getters there and reads the element once every operand is evaluated,
in operand order among the other subscripts read late and the literals.
Elsewhere the element is read where it stands. The explicit form marks
each element read late, wrapped with drops that are still empty, so that
the subscripts read late among the operands of an operation are known by
their form.

:::readable MojoGrimoire.Elab.callMarks MojoGrimoire.Elab.methodMarks MojoGrimoire.Elab.callStanding
*Definition: the operands of a call.* Each argument of a call, of a
method or of a fieldwise initializer that a parameter takes is an operand
read late, one passed `mut` included, which is read late into a temporary
that the call stores back; a call with no signature, but `range`, reads
none so. The
value that a subscript assignment assigns is not one: it is evaluated
where it stands, and a literal there reads its elements in their turn.
:::

:::readable MojoGrimoire.Elab.markExpr MojoGrimoire.Elab.markPlace MojoGrimoire.Elab.markArgs MojoGrimoire.Elab.markValue
*Definition: marking an expression.* An element of an `Int` that is an
operand read late is marked, its base and its index marked inside; its
index is its getter's argument, so an element of an `Int` there is read
late too. The
arguments of calls, methods and function values are operands read late,
as many as their parameters, and so are the arguments of `print`, the operands
of a binary operator other than `and` and `or`, and the elements of a
literal that does not stand. The operand of a unary operator, the
operands of `and` and `or`, the indices of a place and the value of a
statement are not. A literal that stands, the value of a declaration, an
assignment or a `return` that is a list or an array, reads its elements
in their turn, and so do the literals among them.
:::

:::readable MojoGrimoire.Elab.markStmt MojoGrimoire.Elab.markBlock
*Definition: marking a body.* A statement marks its expressions, and the
blocks of a branch or a loop their statements, in the types of the
variables declared before each.
:::

```pins
MojoGrimoire.Elab.callMarks 15181180888626044413

MojoGrimoire.Elab.methodMarks 7219112700335304775

MojoGrimoire.Elab.callStanding 5499537373148699652

MojoGrimoire.Elab.markExpr 11230769161783153449

MojoGrimoire.Elab.markPlace 7181108693423983372

MojoGrimoire.Elab.markArgs 13666132054535753518

MojoGrimoire.Elab.markValue 13363751724213688374

MojoGrimoire.Elab.markStmt 16855074824499072273

MojoGrimoire.Elab.markBlock 14106191866409706601
```
