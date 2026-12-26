import VersoManual
import MojoGrimoire.Check.WriteCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations that write" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.stringWrite MojoGrimoire.Check.stringWriteAll MojoGrimoire.Check.stringWritePart MojoGrimoire.Check.stringWriteRepr MojoGrimoire.Check.stringWriteOpen MojoGrimoire.Check.stringWriteClose MojoGrimoire.Check.writesText MojoGrimoire.Check.hiddenWrite?
*Definition: the operations that write to a writer.* Each takes the writer
$`w` first, by reference.

- `w.write(a, b, …)` on a `String` $`w` appends the text of each argument, as
  `print` writes it, with nothing between them.
- The same call on a writer of any type differs when $`w` is a `String`: it
  gets even one argument alone twice.
- `x.write_to(w)` writes one value once.
- A representation writes a number, a $`\mathsf{Bool}` or a text as `repr` does.
- Two operations stand around the elements of a list. Between them $`w` is no
  `String` for what is written to it.

The last two kinds, and the others for the text of the prelude's functions,
have names that no program can write.
:::

:::readable MojoGrimoire.Check.shownBy
*Definition: what `format` may show.* The template of `format` may ask for the
representation of each argument, so the call needs the function that writes it
for every argument that is a struct, a list or an array.
:::

```pins
MojoGrimoire.Check.stringWrite 9020056917034788589

MojoGrimoire.Check.stringWriteAll 16886026215129803871

MojoGrimoire.Check.stringWritePart 3112311565800032970

MojoGrimoire.Check.stringWriteRepr 6593270490035708629

MojoGrimoire.Check.stringWriteOpen 4890096716301480453

MojoGrimoire.Check.stringWriteClose 8870600503436594743

MojoGrimoire.Check.writesText 500567343856956818

MojoGrimoire.Check.hiddenWrite? 12716932197416559416

MojoGrimoire.Check.shownBy 15579243073633971986
```
