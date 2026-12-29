import VersoManual
import MojoGrimoire.Elab.Flat
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Flat`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Writes that a statement can observe" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Flat.simple MojoGrimoire.Elab.Flat.candidates MojoGrimoire.Elab.Flat.candidates_cover
*Definition.* A simple statement contains no child block. An initialized
declaration can retain the assigned parts of its variable. An assignment
can retain the proper parts among the slots it defines. A store through
a reference defines no slot of its own. When the only possible write is
to a whole variable, or there are no writes, there is no part to retain
regardless of what the name denotes. A single field can still be a
candidate. These candidates cover every proper part the statement defines.
:::

:::readable MojoGrimoire.Elab.Flat.path MojoGrimoire.Elab.Flat.path_value MojoGrimoire.Elab.Flat.path_below MojoGrimoire.Elab.Flat.build MojoGrimoire.Elab.Flat.below MojoGrimoire.Elab.Flat.below_value MojoGrimoire.Elab.Flat.below_name
*Definition of assigned paths.* Put a boundary after the variable name
and before the fields. Every path for that name then lies strictly
below the name alone, even when it has no fields. The boundary leaves
strict containment between places unchanged. Add occurrences from
last to first, prepending each at every enclosing path. Reading one
bucket gives exactly the matching entries in the original order.
:::

:::readable MojoGrimoire.Elab.Flat.present MojoGrimoire.Elab.Flat.present_value (pin := MojoGrimoire.Check.splitPlace) (pin := MojoGrimoire.Check.splitPlace.indexed)
*Theorem about equal paths.* A nonempty terminal means that some
assigned part has this variable and these fields. A transfer on the
way to the field does not change this answer.
:::

:::readable MojoGrimoire.Elab.Flat.slot MojoGrimoire.Elab.Flat.slot_value (pin := MojoGrimoire.Elab.OpenMust.slotWith)
*Theorem about assigned fields.* Before accounting for references,
an ordinary field `x.a` is a slot exactly when its path has a terminal
entry. An entry for `x.a.z` alone does not suffice. If `x` dies field
by field, `x.a` is a slot even without an entry for `x.a`, and `x`
itself is excluded. A subscript such as `x.a[0]` gives no slot even when its path
ends at `x.a`. Testing the terminal where required gives the same
answer as searching all assigned parts.
:::

:::readable MojoGrimoire.Elab.Flat.prepare MojoGrimoire.Elab.Flat.Valid MojoGrimoire.Elab.Flat.prepare_valid MojoGrimoire.Elab.Flat.select MojoGrimoire.Elab.Flat.select_value MojoGrimoire.Elab.Flat.assignment MojoGrimoire.Elab.Flat.assignment_value
*Theorem about selection.* With at most two assigned parts or at most
two statements without child blocks, use direct searches. Otherwise
index the parts once. An initialized declaration of `x` selects every
occurrence for `x`. A declaration without an initializer selects none.
An assignment to a slot `x.a` writes that slot once, then every
part strictly below it. A sibling `x.b` contributes nothing. Two
occurrences of `x.a.z` both contribute, in order. Both ways give the
same candidates and writes.
:::

```pins
MojoGrimoire.Elab.Flat.simple 17432952295744969529

MojoGrimoire.Elab.Flat.candidates 17872081590125168370

MojoGrimoire.Elab.Flat.candidates_cover 18025616244164052615

MojoGrimoire.Check.splitPlace 15208007830925109109

MojoGrimoire.Check.splitPlace.indexed 17080361453271531035

MojoGrimoire.Elab.Flat.path 7365739393659504858

MojoGrimoire.Elab.Flat.path_value 8522231453576265707

MojoGrimoire.Elab.Flat.path_below 3664090277590137537

MojoGrimoire.Elab.Flat.build 14229244714641975948

MojoGrimoire.Elab.Flat.below 11556718909235396811

MojoGrimoire.Elab.Flat.below_value 9678497447293089952

MojoGrimoire.Elab.Flat.below_name 15981512346554345372

MojoGrimoire.Elab.Flat.present 5511020640570525682

MojoGrimoire.Elab.Flat.present_value 16694672622575012965

MojoGrimoire.Elab.Flat.slot 2359218569179213389

MojoGrimoire.Elab.Flat.slot_value 10764343598991449794

MojoGrimoire.Elab.OpenMust.slotWith 9667065127361809122

MojoGrimoire.Elab.Flat.prepare 17913935822965561509

MojoGrimoire.Elab.Flat.Valid 12500427008206003278

MojoGrimoire.Elab.Flat.prepare_valid 2171974381470484520

MojoGrimoire.Elab.Flat.select 8575319510626439359

MojoGrimoire.Elab.Flat.select_value 166245076889093879

MojoGrimoire.Elab.Flat.assignment 17036238128397576816

MojoGrimoire.Elab.Flat.assignment_value 16336577428555650753
```
