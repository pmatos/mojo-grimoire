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
function value, `None`, a pointer, a view or a `StaticString`, or an array of such values copies its bits, and
so does a copy of a struct whose fields all copy their bits, whatever
destructors the struct and its fields have. `Optional[T]` counts as a struct with a field of the type `T`. A `String` or a list copies
its allocation. A struct that is not register-passable and whose copy
copies its bits, such as one of `Int` fields, or of fields of such
structs, is copied at the last use of a variable that holds it, and the
variable then dies: by `return x`, and by giving $`x` to any destination
that owns it. So is, in generic code, a variable whose type is a type parameter
(`copiedAt`). A variable of any other type moves out at its last use
instead.
:::

:::readable MojoGrimoire.Check.quietStructs
*Definition: copies that cannot be told from moves.* A struct with no destructor and no copy or
move initializer of its own, all of whose fields are such values or need no destruction, is
copied and moved alike.
:::

```pins
MojoGrimoire.Check.bitCopyType 5189464114928047619

MojoGrimoire.Check.bitCopyStructs 12887741951086245370

MojoGrimoire.Check.bitCopied 17208664444227872007

MojoGrimoire.Check.quietStructs 14262114725703016040
```
