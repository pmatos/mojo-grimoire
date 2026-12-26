import VersoManual
import MojoGrimoire.Parse.NestedPatterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parts of nested patterns: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.plannedMark MojoGrimoire.Parse.TyEnv.partWaits MojoGrimoire.Parse.TyEnv.partAhead
*Definition: a part that waits.* A part of a pattern waits when its value has
left the tuple but has no name yet. A name is ahead when it is declared before
it gets its value.
:::

:::readable MojoGrimoire.Parse.wholeMark MojoGrimoire.Parse.PlannedPart MojoGrimoire.Parse.innerPattern? MojoGrimoire.Parse.plannedParts
*Definition: the names of a nested pattern.* The names in a pattern for a
tuple are those of its tuples, in the order of the text. The names in a
sequence are not among them: they are declared when the sequence is taken
apart.
:::

:::readable MojoGrimoire.Parse.crossesNames
*Definition: names that cross.* The names of `var a, b = e` cross when `b` gets
its element first: the statements after the pattern read `b` themselves, and `a`
only in a branch or a loop.
:::

:::readable MojoGrimoire.Parse.TyEnv.planPattern
*Rule: the order of declarations and moves.* `var (a, [b], c) = e` with a
tuple of its own declares `a` and `c`, then moves the whole tuple out. `a` gets
its value by one more move, `[b]` is taken apart, and `c`, which comes after a
sequence, gets its value last. In an assignment all parts wait like `c`,
also when no pattern is nested. Names that cross are declared ahead too. They get
their elements in the order of their reads, and die in the reverse order of the
text, as declared variables do. A tuple
that is a place stays where it is, and each name copies its part.

In a `for` over tuples that the loop owns, a plain name stands for its part, and what a `var` after it takes waits like `c`. The tuple
of the plain name stays whole. Each tuple in the pattern is decided by itself: `(x, y), var z` takes the outer one
apart and leaves the inner one whole.
:::

:::readable MojoGrimoire.Parse.firstDeclared?
*Definition: the first name of a pattern.* The names that a pattern declares are counted in the order of
the text, those of the tuples in it at their place. `_` counts too, but not where the pattern stores into a
place.
:::

```pins
MojoGrimoire.Parse.plannedMark 9009327830546085657

MojoGrimoire.Parse.TyEnv.partWaits 9459156955587559732

MojoGrimoire.Parse.TyEnv.partAhead 8976932621029244616

MojoGrimoire.Parse.PlannedPart 13454688655552855807

MojoGrimoire.Parse.innerPattern? 9645551887052873395

MojoGrimoire.Parse.plannedParts 15846611370233023843

MojoGrimoire.Parse.TyEnv.planPattern 6082324619844844356

MojoGrimoire.Parse.wholeMark 14615531855841165811

MojoGrimoire.Parse.firstDeclared? 12826969531193512489

MojoGrimoire.Parse.crossesNames 11886969024587226193
```
