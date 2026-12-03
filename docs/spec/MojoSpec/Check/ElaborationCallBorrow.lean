import VersoManual
import MojoGrimoire.Check.ElaborationCallBorrow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowed arguments at call entry" =>

:::moduleDocs (fingerprint := "10838688702668309296")
:::

:::readable MojoGrimoire.Check.CallBorrow.capture MojoGrimoire.Check.CallBorrow.retainedAtEntry MojoGrimoire.Check.CallBorrow.wholeBinding MojoGrimoire.Check.CallBorrow.read_whole MojoGrimoire.Check.CallBorrow.read_capture (fingerprint := "15846062763591943555")
A place or a named temporary can retain a whole variable until call entry. Its initialized value remains readable for any non-alias access mode. A named one-element Int literal also retains its cell when the parameter convention calls for it.
:::

:::readable MojoGrimoire.Check.CallBorrow.Borrowed MojoGrimoire.Check.CallBorrow.borrowed_kept MojoGrimoire.Check.CallBorrow.reads (fingerprint := "11918814394326820013")
When every retained argument refers to a readable whole binding outside the pre-call destruction list, all of these arguments can still be read after destruction. Reading them preserves the resulting state.
:::

:::readable MojoGrimoire.Check.CallBorrow.call_pre MojoGrimoire.Check.CallBorrow.same_type MojoGrimoire.Check.CallBorrow.method_pre (fingerprint := "9450161116077136574")
A free call can release its distinct readable owned roots before entry under these conditions. A method can do the same, including when its receiver is passed by value and is in that list. Ending the receiver preserves its declared type for method selection.
:::
