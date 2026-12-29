import VersoManual
import MojoGrimoire.Elab.Counted
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Counted`
(ADR-2026-11-15-2030).
-/

#doc (Manual) "Counting the work of a search" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.Counted MojoGrimoire.Elab.Counted.any MojoGrimoire.Elab.Counted.any_value MojoGrimoire.Elab.Counted.contains MojoGrimoire.Elab.Counted.contains_value MojoGrimoire.Elab.Counted.bound MojoGrimoire.Elab.Counted.bound_value
*Definition.* A count accompanies each result. A search inspects each
entry through the first match, or every entry if none matches. This
applies both to membership in a list of places and to the binding of a
name. Each inspected entry counts once, along with any searches the
test itself makes.
:::

:::readable MojoGrimoire.Elab.Counted.filter MojoGrimoire.Elab.Counted.filter_value MojoGrimoire.Elab.Counted.prepend MojoGrimoire.Elab.Counted.prepend_value MojoGrimoire.Elab.Counted.outside MojoGrimoire.Elab.Counted.outside_value
*Definition.* Selecting the entries that pass a test inspects every
entry and counts the work of the test at each. So does keeping the entries
that are not in another list, with a search of that list for each. Prepending one list to
another inspects just the entries of the first list. These counts leave
the resulting lists unchanged.
:::

```pins
MojoGrimoire.Elab.Counted 15471686528572711104

MojoGrimoire.Elab.Counted.any 18165883902943632329

MojoGrimoire.Elab.Counted.any_value 7323387613893030602

MojoGrimoire.Elab.Counted.contains 2826950029833823868

MojoGrimoire.Elab.Counted.contains_value 7039206555542838255

MojoGrimoire.Elab.Counted.bound 1020316712116365754

MojoGrimoire.Elab.Counted.bound_value 14438005600563543228

MojoGrimoire.Elab.Counted.filter 12473819782713897763

MojoGrimoire.Elab.Counted.filter_value 4861166483105691238

MojoGrimoire.Elab.Counted.prepend 4881009670244283025

MojoGrimoire.Elab.Counted.prepend_value 4829444248822352256

MojoGrimoire.Elab.Counted.outside 11984264493701756018

MojoGrimoire.Elab.Counted.outside_value 11973559227643743381
```
