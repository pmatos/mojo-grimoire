import VersoManual
import MojoGrimoire.Parse.ModuleUses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names in an expression" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.namesNothing MojoGrimoire.Parse.renameUses
*Rule: what is no use of a name.* The name after a `.`, the name of an
argument in `f(x=1)`, and the words of the language are not looked up. A word
such as `mut` is one of these only before a name or a bracket, and `raises` only
in the type of a function: elsewhere a program may use both as names. The
variables of a comprehension hide other names inside its brackets. In
`g[Int=Bool]`, `Int` is the name of a parameter of `g`. `Self` outside a struct
is a name of nothing. A name after a `.` that some extension declares is looked up among
the extensions that the use sees.
:::

```pins

MojoGrimoire.Parse.namesNothing 16157886757373480849

MojoGrimoire.Parse.renameUses 14486188013191267731

```
