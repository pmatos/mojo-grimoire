import VersoManual
import MojoGrimoire.Parse.ViewRoots
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The origin of the views in a comprehension" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.partMethod MojoGrimoire.Parse.loopSources MojoGrimoire.Parse.placeRoot MojoGrimoire.Parse.viewRoot MojoGrimoire.Parse.clausesRoot
*Definition: the place that a view is taken from.* A method such as `strip` or `split` gives
parts of its text, and the name of a loop is a part of what the loop walks. So in
`[w.strip() for w in s.split(",")]` each element is a part of `s`, and in
`[w.strip() for w in words]` it is a part of an element of the list `words`.
:::

:::readable MojoGrimoire.Parse.TyEnv.noViews
*Rule: the origin of the list.* The list that the comprehension gives has the origin of that
place.
:::

```pins

MojoGrimoire.Parse.partMethod 17165710893486127325

MojoGrimoire.Parse.loopSources 2296901917103890678

MojoGrimoire.Parse.placeRoot 6418419537870891347

MojoGrimoire.Parse.viewRoot 14471603464114779694

MojoGrimoire.Parse.clausesRoot 1096609049011840669

MojoGrimoire.Parse.TyEnv.noViews 4140153254017748077
```
