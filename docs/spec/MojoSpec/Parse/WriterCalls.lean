import VersoManual
import MojoGrimoire.Parse.WriterCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that write" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isWriter MojoGrimoire.Parse.writesTo MojoGrimoire.Parse.TyEnv.writerCall MojoGrimoire.Parse.TyEnv.earlyCall
*Rule: calls that write.* Let $`w` be a place whose type conforms to `Writer`.
`w.write(a, b)` writes the values of $`a` and $`b` to $`w`, `w.write_string(t)`
a text, `x.write_to(w)` the value of $`x` as `print` writes it, and
`x.write_repr_to(w)` what `repr(x)` gives. Each needs values that can be
written. A struct's own method of the name comes first, but a parameter of type
`Some[Writer]` has the methods that `Writer` promises and no others. `w.write`
is one of three operations, which differ in how often a `String` is given the
text (the section on writers in the chapter on execution): that of a writer
whose type is known, that of a writer of any type, and the one of `x.write_to(w)`.
:::

```pins
MojoGrimoire.Parse.isWriter 16898343086913091754

MojoGrimoire.Parse.writesTo 2612152518303476561

MojoGrimoire.Parse.TyEnv.writerCall 8167473069760294324

MojoGrimoire.Parse.TyEnv.earlyCall 14489327420432560843
```
