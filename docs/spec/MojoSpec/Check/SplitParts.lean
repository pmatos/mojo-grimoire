import VersoManual
import MojoGrimoire.Check.SplitParts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.SplitParts`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Parts that die where paths split: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.fieldPlace MojoGrimoire.Check.strictlyBelow MojoGrimoire.Check.placeRoot MojoGrimoire.Check.assignedPlaces MojoGrimoire.Check.declaredTypes
*Definition: fields and their parts.* A field place is a field of a
variable, at any depth, reached through fields only. A part of it is a place
strictly below it. The places that some statements assign and the variables
that they declare are found at any depth.
:::

:::readable MojoGrimoire.Check.endsSilently MojoGrimoire.Check.startDeaths MojoGrimoire.Check.crossPart
*Definition: a part that dies on its own.* In the explicit form of a body, a
value that is replaced next, with no use before that, dies at the start of
the path. Two paths cross when one starts with the death of a part and the
other with the death of a field of a variable that holds the part. A number,
a `Bool` and a struct that is `TrivialRegisterPassable` end without running
anything, so they never cross; any other struct counts, even one with no
destructor to run.
:::

:::readable MojoGrimoire.Check.splitStmt MojoGrimoire.Check.splitBlock MojoGrimoire.Check.assignsWithin MojoGrimoire.Check.splitPart
*Rule: a part that dies on its own where paths split.* A program with two
paths that cross at the point where they split is `partiallyDestroyed`.
Paths split

- at an `if`, into its two branches;
- at the condition of a loop, into the body and what follows the loop;
- at a statement or a condition that may raise, into what follows it and the
  handler or the cleanup that the error enters. An assignment that may raise
  replaces its place only on the path that goes on.

An `if` or a loop whose condition is a constant does not split. The first
part found is the one reported.
:::

:::readable MojoGrimoire.Check.sourceBodies MojoGrimoire.Check.checkSplitParts
*Definition: the bodies of a program.* They are those that its source writes:
of its functions, in the order of their declarations, and then of the members
of each struct. The rule above holds for each of them, and the first body that
breaks it is the one reported.
:::

```pins
MojoGrimoire.Check.fieldPlace 5604778490975547689

MojoGrimoire.Check.strictlyBelow 2885985283812058810

MojoGrimoire.Check.placeRoot 10118498734787293456

MojoGrimoire.Check.assignedPlaces 12805982037322025232

MojoGrimoire.Check.declaredTypes 8663485468784764058

MojoGrimoire.Check.endsSilently 5377766863141847607

MojoGrimoire.Check.startDeaths 9041988560621179925

MojoGrimoire.Check.crossPart 6477046560815847593

MojoGrimoire.Check.splitStmt 11874840514705219676

MojoGrimoire.Check.splitBlock 10198355061213979312

MojoGrimoire.Check.splitPart 6790613286879570529

MojoGrimoire.Check.checkSplitParts 17858258902464583576

MojoGrimoire.Check.sourceBodies 11681716854190856473

MojoGrimoire.Check.assignsWithin 13468134677658845321
```
