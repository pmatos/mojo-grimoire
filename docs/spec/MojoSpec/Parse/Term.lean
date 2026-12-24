import VersoManual
import MojoGrimoire.Parse.Term
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Term`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a postfix chain reads: readable blocks" =>

:::moduleDocs
:::

A postfix chain has read a place or an expression so far. The next field,
index, transfer or bracket reads from the place that it stands for.

:::readable MojoGrimoire.Parse.Term MojoGrimoire.Parse.Term.toExpr
*Definition: terms.* A postfix chain is a place when it reads fields
or indices of a name or of a call that returns a reference. A
place used where an expression is expected is read as a value.
:::

:::readable MojoGrimoire.Parse.Term.asPlace
*Definition: the place a postfix form reads.* A field, an index or a
transfer reads from a place. After a call or a quoted literal, it reads
from the location that the value names, and so does a field or a method
after an operator expression in parentheses. Any other value has none,
and the program is outside the subset.
:::

:::readable MojoGrimoire.Parse.atVariantType MojoGrimoire.Parse.variantValues
*Rule: brackets and arguments of a variant.* In a file that imports `Variant`, a
type such as `List[Int]` may stand alone in brackets, as in `v[List[Int]]`. The
value of a new variant may be named, `value=x`. A name that no initializer has
is an argument too many.
:::

:::readable MojoGrimoire.Parse.staticValues
*Rule: arguments of a static tuple.* The one value for all elements of a new
static tuple may be named, `fill=x`. Any other name is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.collectionNames MojoGrimoire.Parse.memberTypes MojoGrimoire.Parse.collectionValue
*Rule: arguments of a collection.* A deque or a linked list is made of its elements, or a deque
by keywords alone (`makerNames`). `elements=` takes a value that is a list, but no list literal.
A heap and a `BitSet[n]` take no positional argument. Any other argument is
`noMatchingInit`. After the name of such a type, a `.` begins the name of a member, as in `Counter[Int].fromkeys(xs, 1)`.
:::

:::readable MojoGrimoire.Parse.atListField
*Definition: a field of `List`.* After the prelude name `List`, a field is next when
`.` and a name $`a` follow, and either `List` has no attribute $`a`, or $`a`
is a member of `List` that `=` or an augmented assignment follows.
:::

:::readable MojoGrimoire.Parse.appliedCallee
*Rule: brackets after a member.* The brackets in $`p.m[\mathit{args}](e^*)` hold
arguments of the method $`m` where the arguments read as such. When no call follows,
as in $`p.m[i, j]`, they hold the indices of an element of the field $`m`.
:::

```pins
MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.Term.asPlace 3584553084244433353

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.appliedCallee 3395105416270465912

MojoGrimoire.Parse.atVariantType 1739162804754270839

MojoGrimoire.Parse.variantValues 1941355561996219395

MojoGrimoire.Parse.staticValues 6523938117059805805

MojoGrimoire.Parse.collectionNames 16238285633441767516

MojoGrimoire.Parse.memberTypes 8959211450393929506

MojoGrimoire.Parse.collectionValue 8951300320015419991
```
