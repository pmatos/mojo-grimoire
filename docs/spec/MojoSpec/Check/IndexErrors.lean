import VersoManual
import MojoGrimoire.Check.IndexErrors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Errors of a subscript in a type" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.indexMissing MojoGrimoire.Check.indexNoMatch MojoGrimoire.Check.indexCall MojoGrimoire.Check.indexCallError MojoGrimoire.Check.indexErrorType
*Rule: the error of a subscript in a type.* A subscript inside a type is evaluated as in an expression, and its error is that of the type.
For example, the sum in `List[True + 1]` fails because a Boolean
lacks `__add__`. The same sum with the operands reversed has no
matching method for the integer literal. A failed call within the
subscript retains its error, including the name for an invalid
declaration, convention or origin, the missing conformance for
`traitConformance`, the argument counts for `arityMismatch` and the
unwritable operand for `immutablePlace`.
:::

:::readable MojoGrimoire.Check.indexInvalidType MojoGrimoire.Check.isIndexInvalid
*Order of errors across signatures.* The rule for unnamed parameters
applies to the written signature. A method reached through a subscript
has a signature of its own. Its malformed parameter list gives
`invalidType` for the offending type when the subscript reaches that
method. An unknown name earlier in the enclosing signature still
takes precedence.
:::

```pins
MojoGrimoire.Check.indexInvalidType 15802102634424194906

MojoGrimoire.Check.isIndexInvalid 12347953731298580096

MojoGrimoire.Check.indexMissing 1132771641208717847

MojoGrimoire.Check.indexNoMatch 5826600296834221660

MojoGrimoire.Check.indexCall 4792847060540609736

MojoGrimoire.Check.indexCallError 15984946981910918739

MojoGrimoire.Check.indexErrorType 11017402335989670639
```
