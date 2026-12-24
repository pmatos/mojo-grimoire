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
after an operator expression in parentheses, after a number and after a
list literal. A pointer
made by a cast has one too. A place in parentheses is that place. Any other value
has none, and the program is outside the subset.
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

:::readable MojoGrimoire.Parse.indexWithSelf
*Definition: `Self` in an index.* An index that names `Self` keeps the name of
the struct that it is written in, so a local variable cannot hide the type.
:::

:::readable MojoGrimoire.Parse.noArguments MojoGrimoire.Parse.pointerFrom MojoGrimoire.Parse.layoutQuestion MojoGrimoire.Parse.viewFrom?
*Definition: calls of a type of pointers, and of a size.* After `Pointer[T, o]`
stand the arguments that make a pointer, or `.unsafe_dangling()`, which has none.
`size_of[T]()` and `align_of[T]()` have no arguments either.
`Span[T, o](unsafe_ptr=p, length=n)` makes a view of $`n` values from the
pointer $`p`.
:::

:::readable MojoGrimoire.Parse.appliedCall
*Definition: what follows an applied type.* After `T[…]` stand the arguments
that make a value of the type, in parentheses, or another value by the keyword
`copy` or `move`. After `Atomic[T]` a name may
stand first, `.m(…)`, which calls that operation. The arguments of `Layout[T]`
may have names, and `Layout[T].single()` is the layout of one value.
:::

:::readable MojoGrimoire.Parse.memberOfExpected
*Definition: a member of the expected type.* `.c` and `.c(e, …)` name the
member `c` of the type that is expected where they stand: a case of an `enum`
or a `union`, or a type of numbers where a `DType` is expected. A name follows
the dot.
:::

:::readable MojoGrimoire.Parse.declaredHere
*Definition: a name declared where a value stands.* `var x`, `var (a, b)` and
`ref x` are read as expressions. No such expression is valid.
:::

```pins
MojoGrimoire.Parse.declaredHere 14036172773515861761

MojoGrimoire.Parse.memberOfExpected 8572549951265438737

MojoGrimoire.Parse.noArguments 13750557666787077219

MojoGrimoire.Parse.pointerFrom 15535678932829654230

MojoGrimoire.Parse.layoutQuestion 4021447279826787384

MojoGrimoire.Parse.viewFrom? 2941138764722041096

MojoGrimoire.Parse.appliedCall 4538324243742664311

MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.Term.asPlace 7234191849194093508

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.appliedCallee 3395105416270465912

MojoGrimoire.Parse.indexWithSelf 17945998974165624089
```
