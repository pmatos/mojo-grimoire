import VersoManual
import MojoGrimoire.Check.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Range`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The arguments of range: readable blocks" =>

:::moduleDocs
:::

The arguments of the standard library's `range` in the argument of
`List[u](…)`, which the checking of expressions
(`MojoGrimoire.Check.Expr`) types and then reads in Mojo's order of
passes, as `rangeList` says. Each check is given the checks of the
expressions and places inside the arguments (`Below`), so that it stands
apart from the mutual definition of the checks of expressions.

:::readable MojoGrimoire.Check.typeLiteral MojoGrimoire.Check.typeRangeArgs
*Rule: typing the arguments of `range`.* Each argument of the standard
library's `range` in the argument of $`\mathsf{List}[u](\ldots)` is typed
in the type phase (`inTypePhase`) by the `typeArg` that validation of expressions gives,
and an open literal by its elements, at any depth. The typing gives whether
an argument fits no form of `range`: one that is not an
$`\mathsf{Int}`, or an open literal with an element that is not, at any
depth, or, as the first argument, a literal whose first element, at any
depth, is an empty literal. It also gives whether an argument is an open
literal of $`\mathsf{Int}`s, which Mojo takes for an
$`\mathsf{Int}` and rejects only when it instantiates the call.
:::

:::readable MojoGrimoire.Check.readRangeArgs
*Rule: reading the arguments of `range`.* The arguments are then read in
order as $`\mathsf{Int}`s passed to `read` parameters, and an open
literal's elements in turn: a place once the `checkIndices` it is given
has checked its indices, and any other argument by the check it is given.
An error of the instantiation phase is recorded (`lateErrors`), and the
arguments and elements after it are still read, so that `rangeList`
reports the passes in Mojo's order.
:::

```pins
MojoGrimoire.Check.typeLiteral 12688138807531292794

MojoGrimoire.Check.typeRangeArgs 14569690151887076262

MojoGrimoire.Check.readRangeArgs 4230860511397511241
```
