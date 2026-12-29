import VersoManual
import MojoGrimoire.Elab.OperandDeaths
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.OperandDeaths`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "What dies among the operands: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.OperandDeaths.byRef MojoGrimoire.Elab.OperandDeaths.byRef_value MojoGrimoire.Elab.OperandDeaths.byVal MojoGrimoire.Elab.OperandDeaths.byVal_value MojoGrimoire.Elab.OperandDeaths.outer MojoGrimoire.Elab.OperandDeaths.outer_value
*Definition.* For each slot used by reference, keep every occurrence in
the first operand that uses it by reference. For each slot used by value,
keep every occurrence in the last operand that reads it by value. In both
lists the retained occurrences stay in operand order. A reference
operand that adds no slots leaves the list unchanged without copying
it. Of the slots that die together, only those that no other holds
are destroyed.
:::

:::readable MojoGrimoire.Elab.OperandDeaths.dying_operands
*Theorem: what dies at an operation is among its operands.* Start with
the slots used by reference, followed by those used by value that no
operand uses by reference. Remove every occurrence of a slot live after
the operation. This gives exactly the slots live once the operands are
read that are no longer live once the operation is done.
:::

:::readable MojoGrimoire.Elab.OperandDeaths.drops MojoGrimoire.Elab.OperandDeaths.drops_value MojoGrimoire.Elab.opDropsFound MojoGrimoire.Elab.opDrops_eq_found
*Theorem.* Searching the operands gives the same three lists as
`opDrops`, including repetitions. The owned slots that die when the
operands are read follow the order of their last reads. Those that die
when the operation ends follow the order of the owned slots. The third
list gives the slots live once the operands are evaluated, including
the assigned parts of slots that die. If no slot dies, the search skips
the owned list. For example, when $`-x` reads a single slot and that
slot heads the list of later uses, the search stops at its first entry.
:::

```pins
MojoGrimoire.Elab.OperandDeaths.byRef 14693792782617650337

MojoGrimoire.Elab.OperandDeaths.byRef_value 8343557063481386273

MojoGrimoire.Elab.OperandDeaths.byVal 5320082530501663973

MojoGrimoire.Elab.OperandDeaths.byVal_value 2098493701793812495

MojoGrimoire.Elab.OperandDeaths.outer 12400916403983547244

MojoGrimoire.Elab.OperandDeaths.outer_value 17628905760823586244

MojoGrimoire.Elab.OperandDeaths.dying_operands 11560140595193939777

MojoGrimoire.Elab.OperandDeaths.drops 14035783248147339476

MojoGrimoire.Elab.OperandDeaths.drops_value 13172863268090389840

MojoGrimoire.Elab.opDropsFound 15922254461971119091

MojoGrimoire.Elab.opDrops_eq_found 5750907972952982669
```
