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
parameter is `unexpectedKeyword`. `*e` that the call cannot take is `badUnpack`.
A function that does not convert to the type chosen for it is `typeMismatch`, or `immutablePlace` where the
conversion would change a value that cannot change.
:::

:::readable MojoGrimoire.Check.Signature MojoGrimoire.Check.Signature.allParams MojoGrimoire.Check.Signature.originNames MojoGrimoire.Check.funSig MojoGrimoire.Check.isView MojoGrimoire.Core.Param.passesOn
*Definition: signatures.* What a call needs to know of what it calls is
its signature: the parameter that takes a method's receiver, absent for a
function or a construction; its other parameters; its result; for a result
that is a reference, the parameters, or the parts of them, that it points into; and whether the result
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
MojoGrimoire.Core.Misbinding.error 14282536010613255899

MojoGrimoire.Check.Signature.originNames 15598595201139807371

MojoGrimoire.Check.Signature 17599457398887411969

MojoGrimoire.Check.Signature.allParams 4962188173421032999

MojoGrimoire.Check.funSig 11591130746016848215

MojoGrimoire.Check.isView 7224309436487129453

MojoGrimoire.Core.Param.passesOn 9130461062972524809
```
