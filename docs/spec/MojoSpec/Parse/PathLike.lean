import VersoManual
import MojoGrimoire.Parse.PathLike
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What functions on paths take" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.pathCall MojoGrimoire.Parse.textPath?
*Rule: `PathLike`.* A function of the library on paths takes a `Path`, a text, or
a value of a struct that conforms to `PathLike`. It calls the method `__fspath__`
of such a value once for each argument, in the order of the arguments, and goes on
with the text that this gives. A struct that has the method but does not name the
trait is a `typeMismatch`. A text conforms too, and its `__fspath__()` is the text
as a `String`. `join`, `Path`, `p.joinpath` and `/` take no `PathLike`.

A call whose argument is a place of the type `String` runs the form of the
function for texts, so that what holds the text lives until the call ends.
:::

```pins
MojoGrimoire.Parse.pathCall 7530639616608157098

MojoGrimoire.Parse.textPath? 508221207067687481
```
