import VersoManual
import MojoGrimoire.Comptime.OpenTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types with parameters in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.openFunction? MojoGrimoire.Comptime.namesOpenFunctions MojoGrimoire.Comptime.openType MojoGrimoire.Comptime.usedNames MojoGrimoire.Comptime.aroundMark MojoGrimoire.Comptime.writtenOpen MojoGrimoire.Comptime.typeParams MojoGrimoire.Comptime.describedBy MojoGrimoire.Comptime.writtenFirst
*Definition: function types with parameters in brackets.* `def[n: Int](Int) -> Int` is a trait: what has it can be called with
brackets, `f[3](4)`. It is a bound, alone or joined to others by `&`. `def[n: Int](Int) thin -> Int` is a type, and only a parameter in brackets has a
value of it. The type of a variable, a field or an element cannot be one, an `arityMismatch`. A type or a constant around it may be named in it, and its value is
then a part of the type. The name of a parameter where it is declared, and the words of a message or of a text, name nothing.

Only a `thin` one may have a `where`, which is about its brackets: one that names an argument is `valueAsType`. A parameter may have no name and is then given by position. Of several parameters, one with no name stands before a `/`, and
two with no name are `duplicate`.
:::

:::readable MojoGrimoire.Comptime.declareTyped
*Rule: calls through such a parameter.* In a function with the parameter `f: def[n: Int](Int) thin -> Int where n > 0` in brackets, `f[3]` is a function. The claims
of the type must hold for it, as those of a declared function must.
:::

:::readable MojoGrimoire.Comptime.readTrait
*Rule: function types as bounds.* A function type that bounds a parameter is a trait of the program.
:::

:::readable MojoGrimoire.Comptime.rejectTraits
*Rule: a trait in the place of a type.* The trait `def(A) -> B` is no type, so `Box[def(A) -> B]` and
`List[def(A) -> B]` are `typeMismatch`. A name in it that nothing declares comes first, `unknownVariable`.
:::

```pins
MojoGrimoire.Comptime.openFunction? 3140236968881404769

MojoGrimoire.Comptime.openType 16933835728082896693

MojoGrimoire.Comptime.typeParams 10017344842503435706

MojoGrimoire.Comptime.describedBy 1195414130321169921

MojoGrimoire.Comptime.writtenFirst 11917395449140125058

MojoGrimoire.Comptime.declareTyped 15512794782064017257

MojoGrimoire.Comptime.readTrait 3613226862472305280

MojoGrimoire.Comptime.namesOpenFunctions 6690745645561414367

MojoGrimoire.Comptime.rejectTraits 10319710986616835704

MojoGrimoire.Comptime.usedNames 9131828007537479295

MojoGrimoire.Comptime.aroundMark 11894059941045980127

MojoGrimoire.Comptime.writtenOpen 5674456452639205467
```
