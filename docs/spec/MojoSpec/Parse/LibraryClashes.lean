import VersoManual
import MojoGrimoire.Parse.LibraryClashes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Clashes with a type of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.sampleOf? MojoGrimoire.Parse.libraryClashes
*Rule: constants of a type of the library.* A constant that an extension adds to a list, an array or a
text must not have the name of one of its members. For a lock this is as for a struct of the program.
:::

```pins

MojoGrimoire.Parse.sampleOf? 7873010147939042748

MojoGrimoire.Parse.libraryClashes 13916861032972802716

```
