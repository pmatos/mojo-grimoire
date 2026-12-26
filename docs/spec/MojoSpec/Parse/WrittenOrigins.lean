import VersoManual
import MojoGrimoire.Parse.WrittenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading what is no origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.literalOrigin? MojoGrimoire.Parse.appliedOrigin?
*Definition: a literal or a type where an origin stands.* The program is read as if the literal, or the generic type
with its arguments, were a name that no variable has. The rules for origins then reject it.
:::

:::readable MojoGrimoire.Parse.originIndex MojoGrimoire.Parse.indexSlice MojoGrimoire.Parse.indexBounds MojoGrimoire.Parse.indexTerm MojoGrimoire.Parse.indexOperation MojoGrimoire.Parse.indexChain MojoGrimoire.Parse.indexPostfix MojoGrimoire.Parse.indexAtom MojoGrimoire.Parse.indexArguments MojoGrimoire.Parse.indexEntries MojoGrimoire.Parse.indexLevels MojoGrimoire.Parse.comparisonWords MojoGrimoire.Parse.indexCalls
*Syntax: an index in an origin.* The index in `origin_of(xs[i])` is read as an expression is, with the same order of the
operators. A chain `a < b < c` is `a < b and b < c`. A walrus `:=`, a comprehension, and a call with parameters, such as
`List[Int]()`, are outside the subset there, and so are the library's functions but for a few.
:::

```pins

MojoGrimoire.Parse.literalOrigin? 11401808064492873510

MojoGrimoire.Parse.appliedOrigin? 312582021637038881

MojoGrimoire.Parse.originIndex 17659012409370628030

MojoGrimoire.Parse.indexSlice 14233652173852792438

MojoGrimoire.Parse.indexBounds 5722569451626708686

MojoGrimoire.Parse.indexTerm 9873550192978956779

MojoGrimoire.Parse.indexOperation 1303124352016009163

MojoGrimoire.Parse.indexChain 14281218470319646167

MojoGrimoire.Parse.indexPostfix 5983598908660583195

MojoGrimoire.Parse.indexAtom 6296855026356991241

MojoGrimoire.Parse.indexArguments 11054530535982644856

MojoGrimoire.Parse.indexEntries 7246164097137674681

MojoGrimoire.Parse.indexLevels 17248431872653000716

MojoGrimoire.Parse.comparisonWords 17991351355804376631

MojoGrimoire.Parse.indexCalls 84947204159564586
```
