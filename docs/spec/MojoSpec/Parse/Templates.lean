import VersoManual
import MojoGrimoire.Parse.Templates
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "T-strings that a variable holds" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.templateDecl? MojoGrimoire.Parse.TyEnv.templateLines
*Rule: a t-string holds references.* `var t = t"{x} {f()}"` evaluates the holes from
left to right, once. A hole that names a place borrows it, as `ref` does, and any other
one keeps its value. What writes $`t` reads them then:

```
var x = 3
var t = t"{x} {x + 1}"
x = 5
print(t)    # 5 4
```

A use of $`t` is a use of each place in it, and the values it keeps live as long as
$`t` does. So a place may not be moved away between, and a change of a list ends
a t-string with one of its elements. A t-string that nothing keeps, as in
`_ = t"{f()}"`, evaluates its holes too.

A hole whose value cannot be written gives `noMatchingInit`, after the errors in the
holes themselves.
:::

```pins

MojoGrimoire.Parse.TyEnv.templateDecl? 12419045241934232072

MojoGrimoire.Parse.TyEnv.templateLines 12258725136372622697
```
