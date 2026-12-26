import VersoManual
import MojoGrimoire.Check.NamedValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable block of the section that renders
`MojoGrimoire.Check.NamedValues` (ADR-2026-11-15-2030). It explains the
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names that are no variables: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.namesType MojoGrimoire.Check.namesGeneric MojoGrimoire.Check.namesPreludeTrait MojoGrimoire.Check.importsGeneric MojoGrimoire.Check.overloadedFun MojoGrimoire.Check.missingIterError
*Definition: names that are no variables.* With no variable of the name in
scope, a name is that of a type when the program declares such a struct or
trait, or when it is a type of the prelude that no function of the program
hides. The same holds for the name of a generic type of the library, `List`, `Optional`, or an imported `Set`,
and for a trait of the prelude, `Copyable`: `print(List)` is `notPrintable`. A name that several functions of the program share is overloaded. A
`for` over the name of a type that has `__iter__` is `typeMismatch`, since the
name is no value of that type (`noMatchingMethod` for a type of the library with
parameters), and over any other value without the method
`missingMethod`.
:::

:::readable MojoGrimoire.Check.typeSubscript MojoGrimoire.Check.genericParameters MojoGrimoire.Check.unlistedGenerics MojoGrimoire.Check.lackedError?
*Rule: a member that a name lacks.* In $`S.m`, where $`S` names a struct and no
variable in scope, a member $`m` that $`S` lacks is an unknown attribute of
$`S`, or `notCopyable` for `copy`. A member that $`S` has leaves $`S` to be
looked up, which is `unknownVariable`. The names of the types of the prelude, of
functions and of modules follow the same rule. A trait of the prelude has no member
that its name gives, not even one that it asks for: `Writer.write` is
`unknownAttribute`. A parameter of a generic type has no value while nothing gives it one, so
`Optional.T` is `arityMismatch`; any other member of such a type is an unknown attribute, also of
one that the file imports, such as `Set`. Which members `AddressSpace` has depends on the
machine, so one that it lacks is `violatedConstraint`. A subscript of a type's name
gives the type its parameters, so $`S[0]` is `arityMismatch` where $`S` takes
none, and `notAList` for a trait or a module. A slice there, $`S[0:1]`, is a subscript too. An
origin such as `AnyOrigin` takes a parameter by its name, so its subscript is `arityMismatch` too,
and that of any other origin is `notAList`. Any member or subscript of the
name of several functions is `ambiguousCall`.
A function that the file imports from the
library is like one of the program.
:::

:::readable MojoGrimoire.Check.lackedPart? MojoGrimoire.Check.lackedCall?
*Rule: a part of a member of a type.* In `Int.clamp.x` the method `clamp` has no
members, which is `unknownAttribute`, and in `Int.clamp[0]` it takes no parameters in
brackets, which is `arityMismatch`. In `DType.int8[0]` a constant has no
subscript, which is `notAList`. `String.__len__` is `ambiguousStringLength` in every use. A call `S.m()` on the name of a struct of the program
is checked as a member that $`S` may lack, and one on a type of the library follows
the rule of a member named on a type.
:::

:::readable MojoGrimoire.Check.lackedTarget?
*Rule: an assignment to a member of a type.* Nothing assigns to a method, whatever
follows it in brackets: `Int.copy = 1` and `Int.copy[0] = 1` are both
`immutablePlace`. That holds for `String.__len__ = 1` too, but `String.__len__[0] = 1`
reads the method first, which is `ambiguousStringLength`.
:::

:::readable MojoGrimoire.Check.importedMisfit?
*Rule: a call of an imported function that fits nothing.* A function of the library that is
declared once takes a fixed number of arguments, `arityMismatch`, and one that is
declared several times has no form that fits, `noMatchingInit`.
:::

```pins
MojoGrimoire.Check.unlistedGenerics 1206099601833419627

MojoGrimoire.Check.namesType 1151888783367964666

MojoGrimoire.Check.overloadedFun 6861103713317005701

MojoGrimoire.Check.missingIterError 3729910453523538431

MojoGrimoire.Check.typeSubscript 4776282864535645055

MojoGrimoire.Check.lackedError? 15205396830951357941

MojoGrimoire.Check.lackedPart? 7136040802815351213

MojoGrimoire.Check.lackedCall? 2011483609154305016

MojoGrimoire.Check.genericParameters 422736439424383365

MojoGrimoire.Check.namesGeneric 14453350859531303463

MojoGrimoire.Check.namesPreludeTrait 6428332737771826821

MojoGrimoire.Check.importsGeneric 9570863971755608176

MojoGrimoire.Check.importedMisfit? 1206706432904588468

MojoGrimoire.Check.lackedTarget? 13246851666988775005
```
