import VersoManual
import MojoGrimoire.Parse.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types written in Mojo" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.typeTokens MojoGrimoire.Parse.librarySplice MojoGrimoire.Parse.libraryText MojoGrimoire.Parse.libraryStructs MojoGrimoire.Parse.fromSource MojoGrimoire.Parse.joined
*Definition: a type given by a text.* Some types of the standard library
are defined here by a struct written in Mojo. In that text a name may stand
for a type, as a type parameter does, and each use of the type reads the
text again with the types that its names stand for. A name in the text that
starts with one underscore stands for a name that no program can write. Several
texts can give the methods of one type, each only when its arguments allow it.
:::

```pins
MojoGrimoire.Parse.joined 6447950157798401021

MojoGrimoire.Parse.typeTokens 4314572740277799956

MojoGrimoire.Parse.librarySplice 16157586104162491518

MojoGrimoire.Parse.libraryStructs 9199365798379830822

MojoGrimoire.Parse.fromSource 16367162621310753601

MojoGrimoire.Parse.libraryText 11030155191534118303
```
