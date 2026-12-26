import VersoManual
import MojoGrimoire.Parse.BitSets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BitSets` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Sets of small numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bitCount?
*Definition: the size of a `BitSet`.* It is the number in the brackets of the type, which may be below zero.
:::

:::readable MojoGrimoire.Parse.rangeArguments MojoGrimoire.Parse.bitSetCall?
*Rule: `b.test_range[v, lo=i, hi=j]()`.* The call asks whether every number from $`i` up to $`j`, without $`j` itself, is in the set if $`v` holds,
and whether none is otherwise. By default the range is the whole set. It must hold a number, and lie within the set:
$`0 \le i < j \le n`. Any other is an error of the instantiation, `violatedConstraint`. The value has no default and is a `Bool`; `lo` and `hi` are
given by name only, and the call takes no arguments.
:::

:::readable MojoGrimoire.Parse.bitSetOf?
*Rule: a set from truth values.* `BitSet[n](v)` and `BitSet(v)` take a vector of $`n` truth values, one for each number. A vector of
another length or of other lanes fits no initializer.
:::

```pins
MojoGrimoire.Parse.bitCount? 11703347403810296022

MojoGrimoire.Parse.rangeArguments 808543316811716443

MojoGrimoire.Parse.bitSetCall? 5282505870183359274

MojoGrimoire.Parse.bitSetOf? 17598149350785421813
```
