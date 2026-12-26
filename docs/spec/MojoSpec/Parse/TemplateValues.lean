import VersoManual
import MojoGrimoire.Parse.TemplateValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "T-strings as values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.templatePiece MojoGrimoire.Parse.TyEnv.knownPiece? MojoGrimoire.Parse.TyEnv.templateMade
*Rule: a t-string holds references.* `t"{x} {f()}"` evaluates its holes from
left to right, once. A hole that names a place borrows it, and what writes the t-string reads the place then:

```
var x = 3
var t = (t"{x} {x + 1}", 2)
x = 5
print(t)    # (5 4, 2)
```

A use of the t-string, or of what holds it, is a use of each place in it. So a place may not be moved
away between, and a change of a list ends a t-string with one of its elements.

- A hole with a view of a text, such as `t"{s.strip()}"`, keeps what the view shows when the
  t-string is made. A later change of `s` does not end the t-string.
- A `read` parameter of a type like `Int` has no place, so the t-string holds its value.
- A hole with no type makes the t-string an error, `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.TyEnv.uncalledMethod
*Rule: a method in a hole.* `t"{x.p}"` with a method `p` that nothing calls is the error of `x.p` itself,
`unsupportedBoundMethod`, or `ambiguousCall` for one of several methods.
:::

```pins

MojoGrimoire.Parse.TyEnv.templatePiece 13786368299612379808

MojoGrimoire.Parse.TyEnv.templateMade 10510970792176312816

MojoGrimoire.Parse.TyEnv.knownPiece? 8423946235554064191

MojoGrimoire.Parse.TyEnv.uncalledMethod 8954295738265317819
```
