import VersoManual
import MojoGrimoire.Parse.BindCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BindCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Binding every call of a statement: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bindBinary
*Rule: operators.* An operator gives its operands by position, so a keyword-only
parameter of the method that it calls is not filled.
:::

:::readable MojoGrimoire.Parse.bindPlace MojoGrimoire.Parse.bindExpr MojoGrimoire.Parse.bindList MojoGrimoire.Parse.bindCalls MojoGrimoire.Parse.bindsIndex
*Rule: nested calls.* The calls within the arguments of a call bind before it
does, and those within a subscript before the subscript. A field or a method
that the struct of its value lacks is then an attribute that `__getattr__`
answers, if the struct declares it, and what the attribute gives is called.
:::

:::readable MojoGrimoire.Parse.bindCalled
*Rule: calls of a value of a struct.* A call of a value whose struct has
several `__call__`, one with a type parameter, or one with a default value is
the call of that method by its name, and is resolved as such.
:::

:::readable MojoGrimoire.Parse.bracketsOf MojoGrimoire.Parse.bindSort
*Rule: `sort[…](xs)`.* The brackets may give `stable`, a `Bool` that says whether
equal elements keep their order, and `T`, the type of the elements, both by
keyword. Anything else in them is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.turnFunction MojoGrimoire.Parse.turnCall MojoGrimoire.Parse.bindTurn
*Rule: `rotate_bits_left[k](x)`.* The count $`k` of a turn of bits stands in
brackets, with or without its name `shift`, and is a whole number. The call
binds its argument $`x` as any other call does.
:::

```pins
MojoGrimoire.Parse.bindBinary 16431434603628863863

MojoGrimoire.Parse.bindPlace 4390513363716360384

MojoGrimoire.Parse.bindExpr 18036937904657925104

MojoGrimoire.Parse.bindCalled 16452209243019611361

MojoGrimoire.Parse.bindList 106387392243689538

MojoGrimoire.Parse.bindCalls 10584459060873027930

MojoGrimoire.Parse.bindsIndex 7989490347005198210

MojoGrimoire.Parse.bindSort 11739208403584474822

MojoGrimoire.Parse.bracketsOf 9724442990000781282

MojoGrimoire.Parse.turnFunction 17238745734769611230

MojoGrimoire.Parse.turnCall 16316931514190888672

MojoGrimoire.Parse.bindTurn 17708959770519871421
```
