import VersoManual
import MojoGrimoire.Check.PrintCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The cases of print's arguments" =>

:::moduleDocs (fingerprint := "9522285352872851565")
:::

What `print` does with an argument, one case at a time: a string literal is
written as it is, and any other value is checked by reference at a type it
writes; it checks no arguments when it has none, and otherwise its first,
marks it, and then the rest.

:::readable MojoGrimoire.Check.printArg_str MojoGrimoire.Check.printArg_value MojoGrimoire.Check.printArgs_nil MojoGrimoire.Check.printArgs_cons (fingerprint := "404709201666329285")
An argument of `print` used as a value is a string literal, which it writes as it is, or any other expression, checked by reference, which must be a type that `print` can write. `print` checks no arguments when it has none, and otherwise its first argument, marks it, and then the rest.
:::
