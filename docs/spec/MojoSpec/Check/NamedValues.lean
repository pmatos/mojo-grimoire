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
hides. A name that several functions of the program share is overloaded. A
`for` over the name of a type that has `__iter__` is `typeMismatch`, since the
name is no value of that type, and over any other value without the method
`missingMethod`.
:::

```pins
MojoGrimoire.Check.namesType 1151888783367964666

MojoGrimoire.Check.overloadedFun 6861103713317005701

MojoGrimoire.Check.missingIterError 2596521214693755164
```
