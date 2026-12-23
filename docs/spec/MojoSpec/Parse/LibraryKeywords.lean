import VersoManual
import MojoGrimoire.Parse.LibraryKeywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.LibraryKeywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Keywords in calls of the standard library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.leading MojoGrimoire.Parse.bindLibrary
*Rule: functions and methods.* The arguments bind to the parameters of the one
overload that takes them. When the function has one form and they do not bind to
it, the reason is the error; when it has several, no form matches. The names are
covered where the arguments have no effects out of the order of the parameters,
and no parameter is left out before one that is given.
:::

:::readable MojoGrimoire.Parse.bindText
*Rule: `print` and `String`.* Both take any number of values, `sep` and `end`, and
`print` takes `flush`, which must be a literal here. The values and the keywords
run in the order of the text. Any other keyword is unexpected for `print`, and
no form of `String` matches it.
:::

```pins

MojoGrimoire.Parse.leading 1168414775373922641

MojoGrimoire.Parse.bindLibrary 10879837228314828613

MojoGrimoire.Parse.bindText 7658451260808143610
```
