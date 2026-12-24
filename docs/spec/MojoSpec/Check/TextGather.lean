import VersoManual
import MojoGrimoire.Check.TextGather
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lists of views" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.ViewSource MojoGrimoire.Check.ViewSource.ofTy? MojoGrimoire.Check.ViewSource.ty
*Definition: what the views show.* The views that a comprehension gathers are all parts of one
text, of the texts in one list, or of what one list of views shows.
:::

:::readable MojoGrimoire.Check.GatherOp MojoGrimoire.Check.GatherOp.method MojoGrimoire.Check.GatherOp.ofMethod MojoGrimoire.Check.GatherOp.params
*Rule: a list of views.* `[c for c in s.codepoint_slices()]` is a list whose elements have the
origin of `s`. The comprehension starts from an empty list, and each round adds a view at its
end. The list is a view of `s` too: a change of `s` makes it invalid, also when it has no
elements. `v in l` asks whether an element shows the same text as the view `v`.
:::

```pins

MojoGrimoire.Check.ViewSource 12352591981443067750

MojoGrimoire.Check.ViewSource.ofTy? 4851464121163334935

MojoGrimoire.Check.ViewSource.ty 9338829767757590424

MojoGrimoire.Check.GatherOp 8642039202469522884

MojoGrimoire.Check.GatherOp.method 6205924712870944716

MojoGrimoire.Check.GatherOp.ofMethod 3325388402537749035

MojoGrimoire.Check.GatherOp.params 14291485024446856902
```
