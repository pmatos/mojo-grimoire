import VersoManual
import MojoGrimoire.Parse.ReferenceArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods as arguments without a call" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isReference MojoGrimoire.Parse.severalForms MojoGrimoire.Parse.referenceGiven? MojoGrimoire.Parse.referenceOperand?
*Rule: a method named without a call as an argument.* In `f(v.m)`, where one function `f`
is meant, the argument is a `typeMismatch`. Where there are several functions `f`, or `f` is a type or a
function of the library with several forms, such as `len` or `min`, none of them fits
(`noMatchingInit` for a struct). An operator between a number or a text and `v.m` has no
form that fits either, but `+` and `*` of a String have a single form, and `s + v.m` is a `typeMismatch`.
In a hole of a t-string `v.m` is a value by itself, with the error of its own.
:::

```pins
MojoGrimoire.Parse.isReference 7188111816975162083

MojoGrimoire.Parse.severalForms 9723696944673525737

MojoGrimoire.Parse.referenceGiven? 3768495351973991138

MojoGrimoire.Parse.referenceOperand? 3101481502854973855
```
