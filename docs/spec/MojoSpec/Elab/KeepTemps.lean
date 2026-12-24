import VersoManual
import MojoGrimoire.Elab.KeepTemps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.KeepTemps`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Temporaries that stay: readable blocks" =>

:::moduleDocs
:::

A temporary stays at a call that never returns, as a variable does. So in

```
print(T(1).n)
if c == 1:
    exit(1)
print("end")
```

the value `T(1)` does not die once its number is read. It lives until after
the test, and dies where the path that goes on starts. When several stay, the
last made dies first, in one order with the variables.

A temporary belongs to the block of its statement: it stays at a call later in
that block, or in a block inside it, and dies at once when no such call
follows. These operands are blocks of their own, so that their temporaries die
once their value is known:

- the right operand of `and` and of `or`;
- the first and the last operand of `a if c else b`, but not its test;
- the test of an `elif`.

The test of an `if` belongs to the block around the `if`. So `else:` with an
`if` alone in it differs from `elif`: the test of that `if` belongs to the
`else` block. The test of a `while` belongs to each turn of the loop: its
temporaries stay at a call in the body, and not at one after the loop.

:::readable MojoGrimoire.Elab.filledTemps MojoGrimoire.Elab.filledAll MojoGrimoire.Elab.filledAt MojoGrimoire.Elab.filledBy
*Definition: the temporaries that a statement makes.* These are the hidden
variables that have a value once the statement is done, or, of an `if` or a
loop, its test, whatever the values of its operands are. Those of the right
operand of `and` and `or`, which may not run, are left out.
:::

:::readable MojoGrimoire.Elab.useTemps MojoGrimoire.Elab.keepStmt MojoGrimoire.Elab.keepBlock
*Rule: a call that never returns uses every temporary.* It uses each
temporary made by a statement before it in its block, by the call's own
statement, or by a statement before the one that holds it in a block around
it. It also uses those of the test of an `if` or a `while` that it stands in,
unless the test is that of an `elif` (`MojoGrimoire.Core.isElif`). The use has no end, as that of the
variables has none: it stands in the same loop, which starts with the hidden
variable `foreverName`.
:::

:::readable MojoGrimoire.Elab.namedTemps
*Definition: the hidden variables of a body.* They are those of `tempBlock`.
In a body with a call that never returns, each use above is added.
:::

```pins
MojoGrimoire.Elab.filledTemps 14811399205381015330

MojoGrimoire.Elab.filledAll 4035648263210568981

MojoGrimoire.Elab.filledAt 6731899077345043752

MojoGrimoire.Elab.filledBy 12096276511428630264

MojoGrimoire.Elab.useTemps 786677574130613234

MojoGrimoire.Elab.keepStmt 5349143628242004934

MojoGrimoire.Elab.keepBlock 4883104283186147750

MojoGrimoire.Elab.namedTemps 17724111730798490325
```
