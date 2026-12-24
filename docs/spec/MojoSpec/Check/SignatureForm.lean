import VersoManual
import MojoGrimoire.Check.SignatureForm
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures" =>

:::moduleDocs
:::

What a call needs to know of what it calls.

:::readable MojoGrimoire.Core.Misbinding.error
*Rule: the error of arguments that do not bind.* A missing argument and a
positional argument too many are `arityMismatch`, and a keyword that fills no
parameter is `unexpectedKeyword`.
:::

:::readable MojoGrimoire.Core.CaseFault.error
*Definition: the errors of patterns and cases.* A pattern that is none or fits
no value of the type is `invalidPattern`, a case or a field that the type lacks
`unknownAttribute`, a value written for the type of a pattern `valueAsType`, and an
unknown name there `invalidType`. A case with no type is `caseWithoutType`, and a
reference to a new value used by value `escapingReference`.
:::

:::readable MojoGrimoire.Check.Signature MojoGrimoire.Check.Signature.allParams MojoGrimoire.Check.funSig MojoGrimoire.Check.isView MojoGrimoire.Check.originParam
*Definition: signatures.* What a call needs to know of what it calls is
its signature: the parameter that takes a method's receiver, absent for a
function or a construction; its other parameters; its result; for a result
that is a reference, the parameters it points into; and whether the result
has a generic type, which Mojo builds in place whatever type it stands
for. An `out` result has no origin. Remove it from the parameters
before assigning the first remaining parameter to a method's receiver.
For example, `def get(out r: Int, t: T)` and `def get(t: T, out r: Int)`
both take `t` as receiver and return an integer.
A result that is a view points into parameters as a reference does. A result
with the origin of a parameter that is a view can change what the argument
can change.
A list of views of a text counts as a view, since it refers to that text.
:::

```pins
MojoGrimoire.Core.CaseFault.error 16421899882076073151

MojoGrimoire.Core.Misbinding.error 12220258167237038533

MojoGrimoire.Check.Signature 2300470404853162033

MojoGrimoire.Check.Signature.allParams 4962188173421032999

MojoGrimoire.Check.funSig 1549491303206443590

MojoGrimoire.Check.isView 7224309436487129453

MojoGrimoire.Check.originParam 884071956602415000
```
