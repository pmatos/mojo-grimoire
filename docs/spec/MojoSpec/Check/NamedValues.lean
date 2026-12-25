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

:::readable MojoGrimoire.Check.namesType MojoGrimoire.Check.namesGeneric MojoGrimoire.Check.namesPreludeTrait MojoGrimoire.Check.overloadedFun MojoGrimoire.Check.missingIterError
*Definition: names that are no variables.* With no variable of the name in
scope, a name is that of a type when the program declares such a struct or
trait, or when it is a type of the prelude that no function of the program
hides. The same holds for the name of a generic type of the library, `Optional`,
and for a trait of the prelude, `Copyable`. A name that several functions of the program share is overloaded. A
`for` over the name of a type that has `__iter__` is `typeMismatch`, since the
name is no value of that type (`noMatchingMethod` for a type of the library with
parameters), and over any other value without the method
`missingMethod`.
:::

:::readable MojoGrimoire.Check.typeSubscript MojoGrimoire.Check.lackedError?
*Rule: a member that a name lacks.* In $`S.m`, where $`S` names a struct and no
variable in scope, a member $`m` that $`S` lacks is an unknown attribute of
$`S`, or `notCopyable` for `copy`. A member that $`S` has leaves $`S` to be
looked up, which is `unknownVariable`. The names of the types of the prelude, of
functions and of modules follow the same rule. A subscript of a type's name
gives the type its parameters, so $`S[0]` is `arityMismatch` where $`S` takes
none, and `notAList` for a trait or a module. Any member or subscript of the
name of several functions or methods is `ambiguousCall`. A function that the file imports from the
library is like one of the program.
:::

:::readable MojoGrimoire.Check.importedMisfit?
*Rule: a call of an imported function that fits nothing.* A function of the library that is
declared once takes a fixed number of arguments, `arityMismatch`, and one that is
declared several times has no form that fits, `noMatchingInit`.
:::

```pins
MojoGrimoire.Check.namesType 1151888783367964666

MojoGrimoire.Check.overloadedFun 6861103713317005701

MojoGrimoire.Check.missingIterError 3729910453523538431

MojoGrimoire.Check.typeSubscript 4776282864535645055

MojoGrimoire.Check.lackedError? 7531002948818211160

MojoGrimoire.Check.namesGeneric 14453350859531303463

MojoGrimoire.Check.namesPreludeTrait 6428332737771826821

MojoGrimoire.Check.importedMisfit? 1206706432904588468
```
