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
that holds it.

:::readable MojoGrimoire.Elab.borrowOf MojoGrimoire.Elab.borrowArgs MojoGrimoire.Elab.byRefPlaces MojoGrimoire.Elab.buildPlaces MojoGrimoire.Elab.addPre MojoGrimoire.Elab.replacePlaces MojoGrimoire.Elab.buildInPlace
*Definition: values built in place.* Mojo builds the value of a call or
of a copy in the place it is assigned to. For an element, $`l[i] = e`, and
through a reference bound with `ref`, $`r = e`, when $`e` builds a dropped
value in place, as a call, a method call, an initializer or a copy does,
the old value there dies once the operands that $`e` reads are read,
before it runs, after what else dies then: the operation gets the place
last among the places it destroys once its operands are read. That is so
unless $`e` reads by reference a place that the element or reference may
overlap, or a place that holds one, among the places of its operands and
the references they return (`byRefPlaces`, `buildPlaces`,
`replacePlaces`): then the old value dies when the new value is stored, as
it does when the operation returns a reference and when $`e` builds no
dropped value. Two places are read as one when one is the
other, a part of it, or a place that holds it, unless a field name tells
them apart at the same depth; elements are compared by their place, not
their index, since two indices may agree at run time (`apartPlaces`). So
$`r = p.a` followed by $`f(p.b)`, and $`l[0] = f(m[0])`, build in place,
while $`f(p.a)`, $`f(p)` and $`l[0]` followed by $`f(l[1])` end the old
value when the new one is stored.
:::

```pins
MojoGrimoire.Elab.borrowOf 4794042708157391407

MojoGrimoire.Elab.borrowArgs 8290347320000332038

MojoGrimoire.Elab.byRefPlaces 16016987595915792829

MojoGrimoire.Elab.buildPlaces 17463752247855124710

MojoGrimoire.Elab.addPre 16066148363864595109

MojoGrimoire.Elab.replacePlaces 16435036622570885351

MojoGrimoire.Elab.buildInPlace 7887719869392839007
```
