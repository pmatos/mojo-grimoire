import VersoManual
import MojoGrimoire.Soundness.ListTemporary
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a list literal for reading" =>

:::moduleDocs
:::

Consider a call `f([x, 2], bump(x))` where `f` reads a list of integers and `bump` changes the integer `x`. The first argument locates `x`. The second changes it. Only then is the list built, with the new value of `x` followed by `2`.

:::readable MojoGrimoire.Soundness.checkListTemporary
Suppose each scalar expression in the literal, when accepted as an owned element, has the element type and the prescribed read places. If the literal is accepted for a read-only list parameter, the literal and the parameter have the same element type, even for an empty list. Each element has that type. The temporary itself contributes no borrowed place.
:::

:::readable MojoGrimoire.Soundness.listTemporary_rank
A pending list whose operands are all scalar values or locations is read at the ordinary argument rank, after late subscripts and before transfers.
:::

:::readable MojoGrimoire.Soundness.prepareArg_listTemporary_order MojoGrimoire.Soundness.prepareArg_listTemporary
Given a matching frame and safe calls at smaller fuel, a well-typed list of integer or boolean expressions prepares one operand per element, from left to right. The pending argument holds those operands. They are valid in the store the last element leaves, with the usual allowance for scalar overwrites.
:::

:::readable MojoGrimoire.Soundness.loadArg_listTemporary
Later arguments may overwrite scalars. Reading the temporary takes each operand's value from this later store, in list order, and appends one cell holding the narrowed list of the declared type. The argument names that fresh root. All earlier cells and the output are unchanged by this step. As elsewhere, a run may stop at an invalid index or exhaust its budget.
:::

```pins
MojoGrimoire.Soundness.checkListTemporary 1433145423647574775

MojoGrimoire.Soundness.listTemporary_rank 453530187420915551

MojoGrimoire.Soundness.prepareArg_listTemporary_order 9326920625688522498

MojoGrimoire.Soundness.prepareArg_listTemporary 9748964497815493462

MojoGrimoire.Soundness.loadArg_listTemporary 4094788527988204515
```
