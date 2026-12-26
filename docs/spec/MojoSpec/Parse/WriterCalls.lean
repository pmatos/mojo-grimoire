import VersoManual
import MojoGrimoire.Parse.WriterCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that write" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isWriter MojoGrimoire.Parse.writesTo MojoGrimoire.Parse.reprWrite MojoGrimoire.Parse.writingCall MojoGrimoire.Parse.TyEnv.earlyCall
*Rule: calls that write.* Let $`w` be a place whose type conforms to `Writer`.
`w.write(a, b)` writes the values of $`a` and $`b` to $`w`, `w.write_string(t)`
a text, `x.write_to(w)` the value of $`x` as `print` writes it, and
`x.write_repr_to(w)` what `repr(x)` gives. Each needs values that can be
written. A call that returns a reference to a writer is such a place. A struct's own method of the name comes first, but a parameter of type
`Some[Writer]` has the methods that `Writer` promises and no others. Each call
is one of the operations that write, which differ in how often a `String` is given the
text (the section on writers in the chapter on execution). `d.keys()`, `d.values()` and `d.items()` are no such calls and
make an iterator (`TyEnv.entriesCall?`), as do `s.codepoints()` and the other methods that give the parts of a text
(`TyEnv.textIterator?`), and `d.fromkeys(ks, v)` makes a dictionary (`TyEnv.fromKeys?`).
:::

```pins
MojoGrimoire.Parse.isWriter 16898343086913091754

MojoGrimoire.Parse.writesTo 2612152518303476561

MojoGrimoire.Parse.TyEnv.earlyCall 11230829842256509626

MojoGrimoire.Parse.reprWrite 12753647731270175282

MojoGrimoire.Parse.writingCall 8526456030856734626
```
