import VersoManual
import MojoGrimoire.Check.BitCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies that copy bits" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.bitCopyType MojoGrimoire.Check.bitCopyStructs MojoGrimoire.Check.bitCopied
*Definition: a copy that copies bits.* A copy of an `Int`, a `Bool`, a
function value, `None`, or an array of such values copies its bits, and
so does a copy of a struct whose fields all copy their bits, whatever
destructors the struct and its fields have. A `String` or a list copies
its allocation. A struct that is not register-passable and whose copy
copies its bits, such as one of `Int` fields, or of fields of such
structs, is copied at the last use of a variable that holds it, and the
variable then dies: by `return x`, and by giving $`x` to any destination
that owns it. A variable of any other type moves out at its last use
instead.
:::

```pins
MojoGrimoire.Check.bitCopyType 13304255487370208874

MojoGrimoire.Check.bitCopyStructs 1994276349281940360

MojoGrimoire.Check.bitCopied 17208664444227872007
```
