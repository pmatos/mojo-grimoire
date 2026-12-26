import VersoManual
import MojoGrimoire.Parse.TemplateTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of t-strings" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.templateTy MojoGrimoire.Parse.templateField
*Definition: the type of a t-string.* The type `TString[…]` of a t-string has the types
of its parts, in their order. A hole that names a place, or gives a value that no variable holds, is a
pointer that only reads, so the type names its origin. No two t-strings of a program have the
same type.
:::

:::readable MojoGrimoire.Parse.valueTemplateDecl
*Rule: what a t-string can do.* It can be moved and written, and not copied. `var n = m` of
a t-string $`m` is `implicitCopy`. It writes its parts one after the other, and reads what a
hole names then, each time that it is written. `repr` of a t-string is `TString()`, which tells nothing
of its parts, also where a tuple holds it.
:::

```pins

MojoGrimoire.Parse.templateTy 1078136772183748071

MojoGrimoire.Parse.templateField 8416903606687802406

MojoGrimoire.Parse.valueTemplateDecl 10252863656698320933
```
