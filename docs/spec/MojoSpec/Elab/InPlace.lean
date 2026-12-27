import VersoManual
import MojoGrimoire.Elab.InPlace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.InPlace`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values built in place: readable blocks" =>

:::moduleDocs
:::

An assignment of an element, $`l[i] = e`, or through a reference bound with
`ref`, $`r = e`, builds the new value in the place it names unless the
operation that reads it also reads a place that overlaps that place, or one
that holds it, or the operation may raise.

:::readable MojoGrimoire.Elab.borrowOf MojoGrimoire.Elab.borrowArgs MojoGrimoire.Elab.byRefPlaces MojoGrimoire.Elab.buildPlaces MojoGrimoire.Elab.addPre MojoGrimoire.Elab.replacePlaces MojoGrimoire.Elab.opRaises MojoGrimoire.Elab.diesFirst MojoGrimoire.Elab.buildInPlace
*Definition: values built in place.* Mojo builds the value of a call or
of a copy in the place it is assigned to. For an element, $`l[i] = e`, and
through a reference bound with `ref`, $`r = e` and $`r.x = e`, when $`e` builds a dropped
value in place, as a call, a method call, an initializer or a copy does,
the old value there dies once the operands that $`e` reads are read,
before it runs, after what else dies then: the operation gets the place
last among the places it destroys once its operands are read. That is so
unless $`e` reads by reference a place that the element or reference may
overlap, or a place that holds one, among the places of its operands and
the references they return (`byRefPlaces`, `buildPlaces`,
`replacePlaces`): then the old value dies when the new value is stored, as
it does when $`e` builds no dropped value. Two places are read as one when one is the
other, a part of it, or a place that holds it, unless a field name tells
them apart at the same depth; elements are compared by their place, not
their index, since two indices may agree at run time (`apartPlaces`). So
$`r = p.a` followed by $`f(p.b)`, and $`l[0] = f(m[0])`, build in place,
while $`f(p.a)`, $`f(p)` and $`l[0]` followed by $`f(l[1])` end the old
value when the new one is stored. So does an operation declared `raises`
(`opRaises`): the old value outlives it, and stays when it raises.
:::

:::readable MojoGrimoire.Elab.addPost MojoGrimoire.Elab.copiedReferent
*Definition: a value copied from a returned reference.* When $`e` is a call
that returns a reference, $`l[0] = x.get()`, the value is copied into its
place from where the reference points, once the call is done. The old value
dies between the two: after the body of the call has run, and before the
copy, whether or not the call is declared `raises`. That is so unless the reference may
point into a place that overlaps the one assigned to. When the call raises, nothing is
copied and the old value stays.
:::

```pins
MojoGrimoire.Elab.borrowOf 17056079415895308893

MojoGrimoire.Elab.opRaises 6239542407484481433

MojoGrimoire.Elab.borrowArgs 13253407691955232367

MojoGrimoire.Elab.byRefPlaces 4276595503044398576

MojoGrimoire.Elab.buildPlaces 2226503236895111989

MojoGrimoire.Elab.addPre 13144252935158037920

MojoGrimoire.Elab.replacePlaces 6921134221320546964

MojoGrimoire.Elab.buildInPlace 12055419831438889240

MojoGrimoire.Elab.diesFirst 1053838523965034187

MojoGrimoire.Elab.addPost 1238948930910663628

MojoGrimoire.Elab.copiedReferent 6797771823049246352
```
