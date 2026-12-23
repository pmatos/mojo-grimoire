import VersoManual
import MojoGrimoire.Comptime.TraitDefaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default values that a trait declares: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.inheritedKeys MojoGrimoire.Comptime.withInherited
*Rule: inherited methods.* A struct that takes a method from a trait takes its
default values too, with `Self` the struct.
:::

:::readable MojoGrimoire.Comptime.traitGives MojoGrimoire.Comptime.filledFrom MojoGrimoire.Comptime.withTraitValues
*Rule: calls through a type parameter.* A body that takes a type parameter
`X: Tr` is checked once, against `Tr`. So a call `x.f()` or `X.f()` in it may
leave out what `Tr` gives a default value, and takes the value of `Tr`, also
when the method of the struct that runs declares another or none. A default
value that only the struct declares is of no use there: leaving out its argument
is `arityMismatch`. A call on a value of the struct itself takes the struct's
own default values.
:::

```pins
MojoGrimoire.Comptime.inheritedKeys 14187575059118668823

MojoGrimoire.Comptime.withInherited 3772104167687922349

MojoGrimoire.Comptime.traitGives 3785093060603504028

MojoGrimoire.Comptime.filledFrom 3603307059324128900

MojoGrimoire.Comptime.withTraitValues 8460108044820507499
```
