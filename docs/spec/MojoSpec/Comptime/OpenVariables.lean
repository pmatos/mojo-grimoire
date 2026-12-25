import VersoManual
import MojoGrimoire.Comptime.OpenVariables
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Variables of open types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ownerOf MojoGrimoire.Comptime.holdsOpen MojoGrimoire.Comptime.completedTy MojoGrimoire.Comptime.fitsLoosely MojoGrimoire.Comptime.openVariable
*Rule: a variable of an open type.* In `var x: P[3, _] = e` the first value tells
what is open: by its type, or by a conversion that determines it, as in
`var x: Optional = 3`. From then on `x` has that one type. A value that does not
tell all is a `typeMismatch`, and a literal in brackets or braces that does not is
`noMatchingInit`, `[]` and `{}` among them. The elements of a comprehension come too late to
tell anything: it is a `typeMismatch`, or `missingMethod` for a type that cannot be
filled so. An open type inside the type of a variable,
`List[P[3, _]]`, is a `typeMismatch`, and an open type without a first value is
`invalidType`. The same holds for `ref y: P = x`.

A default value that names a parameter which the type leaves open is not compared
with what the value has: for `struct Z[a: Int, b: Int = a + 1]`,
`var x: Z[_] = Z[3, 9](1)` gives `x` the type `Z[3, 9]`. As the type of an
argument, `Z[_]` does not take a `Z[3, 9]`.
:::

:::readable MojoGrimoire.Comptime.Meaning.written? MojoGrimoire.Comptime.sourceWithLocals MojoGrimoire.Comptime.openedHead
*Rule: open types inside a function.* A constant of a block may name an open type, as
one of the file may: after `comptime Q = P[3, _]`, `var x: Q = e` takes the rest from
`e`. A function inside another, a closure too, may take arguments of open types. What
these leave open are parameters of its own, which only the arguments of a call give.
:::

```pins
MojoGrimoire.Comptime.fitsLoosely 167224236063126536

MojoGrimoire.Comptime.ownerOf 3098836395563312470

MojoGrimoire.Comptime.holdsOpen 1682251579162403660

MojoGrimoire.Comptime.completedTy 14062157849477482822

MojoGrimoire.Comptime.openVariable 11722382631521223671

MojoGrimoire.Comptime.Meaning.written? 4546431754456500310

MojoGrimoire.Comptime.sourceWithLocals 11427234065446928424

MojoGrimoire.Comptime.openedHead 17002786317208640817
```
