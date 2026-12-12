import VersoManual
import MojoGrimoire.Check.ElaborationCallBorrow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowed arguments at call entry" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallBorrow.capture MojoGrimoire.Check.CallBorrow.retainedAtEntry MojoGrimoire.Check.CallBorrow.wholeBinding MojoGrimoire.Check.CallBorrow.read_whole MojoGrimoire.Check.CallBorrow.read_capture
A place or a named temporary can retain a whole variable until call entry. Its initialized value remains readable for any non-alias access mode. A named one-element Int literal also retains its cell when the parameter convention calls for it.
:::

:::readable MojoGrimoire.Check.CallBorrow.Borrowed MojoGrimoire.Check.CallBorrow.borrowed_kept MojoGrimoire.Check.CallBorrow.reads
When every retained argument refers to a readable whole binding outside the pre-call destruction list, all of these arguments can still be read after destruction. Reading them preserves the resulting state.
:::

:::readable MojoGrimoire.Check.CallBorrow.call_pre MojoGrimoire.Check.CallBorrow.same_type MojoGrimoire.Check.CallBorrow.method_pre
A free call can release its distinct readable owned roots before entry under these conditions. A method can do the same, including when its receiver is passed by value and is in that list. Ending the receiver preserves its declared type for method selection.
:::

```pins
MojoGrimoire.Check.CallBorrow.capture 4927574124120547325

MojoGrimoire.Check.CallBorrow.retainedAtEntry 13558949802786879368

MojoGrimoire.Check.CallBorrow.wholeBinding 15517332415920916273

MojoGrimoire.Check.CallBorrow.read_whole 16943645694537025958

MojoGrimoire.Check.CallBorrow.read_capture 4323954302374937535

MojoGrimoire.Check.CallBorrow.Borrowed 16892897662368435881

MojoGrimoire.Check.CallBorrow.borrowed_kept 10140944665279794674

MojoGrimoire.Check.CallBorrow.reads 13379259199682296096

MojoGrimoire.Check.CallBorrow.call_pre 9106385217360915114

MojoGrimoire.Check.CallBorrow.same_type 4194544164761922830

MojoGrimoire.Check.CallBorrow.method_pre 1391144064788019119
```
