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

:::readable MojoGrimoire.Check.namesType MojoGrimoire.Check.overloadedFun MojoGrimoire.Check.missingIterError
*Definition: names that are no variables.* With no variable of the name in
scope, a name is that of a type when the program declares such a struct or
trait, or when it is a type of the prelude that no function of the program
hides. A generic type without its parameters, such as `List`, is a value like any other
type: `print(List)` is `notPrintable`. A name that several functions of the program share is overloaded. A
`for` over the name of a type that has `__iter__` is `typeMismatch`, since the
name is no value of that type, and over any other value without the method
`missingMethod`.
:::

:::readable MojoGrimoire.Check.typeSubscript MojoGrimoire.Check.genericParameters MojoGrimoire.Check.lackedError?
*Rule: a member that a name lacks.* In $`S.m`, where $`S` names a struct and no
variable in scope, a member $`m` that $`S` lacks is an unknown attribute of
$`S`, or `notCopyable` for `copy`. A member that $`S` has leaves $`S` to be
looked up, which is `unknownVariable`. The names of the types of the prelude, of
functions and of modules follow the same rule. A trait of the prelude has no member
that its name gives, not even one that it asks for: `Writer.write` is
`unknownAttribute`. A parameter of a generic type has no value while nothing gives it one, so
`Optional.T` is `arityMismatch`; any other member of such a type is an unknown attribute. A subscript of a type's name
gives the type its parameters, so $`S[0]` is `arityMismatch` where $`S` takes
none, and `notAList` for a trait or a module. Any member or subscript of the
name of several functions is `ambiguousCall`.
:::

```pins
MojoGrimoire.Check.namesType 17122942782024727701

MojoGrimoire.Check.overloadedFun 6861103713317005701

MojoGrimoire.Check.missingIterError 2596521214693755164

MojoGrimoire.Check.typeSubscript 4776282864535645055

MojoGrimoire.Check.lackedError? 4555935025326756160

MojoGrimoire.Check.genericParameters 16737038166610676387
```
