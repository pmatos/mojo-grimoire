import VersoManual
import MojoGrimoire.Parse.TextFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.textFunction (pin := MojoGrimoire.Parse.stringCall)
*Rule: `ord`, `ascii`, `atol` and `atof`.* A call of one of these is the operation
on its first argument. `ord` has several forms, so a call with
arguments that fit none of them has no matching function. The others have one, and
the argument that does not fit is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.textConversion MojoGrimoire.Parse.lastingBytes MojoGrimoire.Parse.TyEnv.decodedText
*Rule: texts made of views and bytes.* `StringSpan(t)` is a view of all of `t`, and
`StaticString(t)` needs a literal. `String(unsafe_from_utf8=b)` is the text that the bytes `b`
spell in UTF-8. `String(from_utf8=b)` checks them, and raises an error that names the
first byte that is not part of a character. `StringSpan` with either keyword is a view of the
bytes, with their origin, and `StaticString` takes only the bytes of a literal. A list literal
as `b` is one of `UInt8`. An iterator, such as `reversed(b)`, fits
neither keyword, `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.codepointConversion MojoGrimoire.Parse.codepointMade
*Rule: `Codepoint`.* `Codepoint(t)` is the codepoint of a text that holds one, and raises as
`ord` does when it holds another number of them. `Codepoint(n)` takes a `UInt8`.
`Codepoint.ord(t)` is `Codepoint(t)`. A value `c` of the type gives the same with `c.ord(t)` and `c.from_u32(n)`.
:::

:::readable MojoGrimoire.Parse.textConstant? MojoGrimoire.Parse.TyEnv.textMember
*Rule: the constants of `String`.* `String.digits` is a literal, and so is `s.digits`
for a variable or a field `s` that holds a `String`. Each constant has a second
name in capitals, such as `String.DIGITS`.
:::

```pins
MojoGrimoire.Parse.textFunction 13618406091226142628

MojoGrimoire.Parse.stringCall 11573717096956884925

MojoGrimoire.Parse.textConstant? 18413780715957739635

MojoGrimoire.Parse.TyEnv.textMember 12838296342198684048

MojoGrimoire.Parse.codepointConversion 8828193432444412848

MojoGrimoire.Parse.textConversion 6195212689300180468

MojoGrimoire.Parse.lastingBytes 5141324979436884193

MojoGrimoire.Parse.TyEnv.decodedText 15686191967204243088

MojoGrimoire.Parse.codepointMade 10238744704622333173
```
