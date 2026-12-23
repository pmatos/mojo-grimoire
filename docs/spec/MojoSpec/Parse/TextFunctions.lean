import VersoManual
import MojoGrimoire.Parse.TextFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.textFunction (pin := MojoGrimoire.Parse.stringCall)
*Rule: `ord`, `ascii`, `atol` and `atof`.* A call of one of these is the operation
on its first argument. `ord` has several forms, so a call with
arguments that fit none of them has no matching function. The others have one, and
the argument that does not fit is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.textConstant? MojoGrimoire.Parse.TyEnv.textMember
*Rule: the constants of `String`.* `String.digits` is a literal, and so is `s.digits`
for a variable `s` that holds a `String`. Each constant has a second
name in capitals, such as `String.DIGITS`.
:::

```pins
MojoGrimoire.Parse.textFunction 11546551938401090266

MojoGrimoire.Parse.stringCall 11784626081893857590

MojoGrimoire.Parse.textConstant? 18413780715957739635

MojoGrimoire.Parse.TyEnv.textMember 17987349889912885986
```
