import VersoManual
import MojoGrimoire.Check.Traits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Traits`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declared traits: readable blocks" =>

:::moduleDocs (fingerprint := "12163663626649850881")
:::

The rules that the traits a struct declares set on its declaration.

:::readable MojoGrimoire.Check.checkCopyField (fingerprint := "3576141401962622404")
*Rule: the method `copy`.* A struct whose values a trait makes copyable,
explicitly or implicitly, `Copyable`, `ImplicitlyCopyable` or
`TrivialRegisterPassable`, has the method `copy`, so a field named `copy`
redefines it, `duplicate`. `Movable` alone gives no such method. The
struct's declaration reports it at its end, before the struct's other
methods and every body.
:::

:::readable MojoGrimoire.Check.checkCopying (fingerprint := "17983228025407974730")
*Rule: copyable structs.* A struct that declares `Copyable` gets a copy
initializer synthesized from its fields, so each field's type must be
copyable; one that declares `ImplicitlyCopyable` needs each field's type
implicitly copyable. Otherwise the struct is rejected with
`uncopyableField`, naming its first such field, at the declaration, even
when nothing copies the struct. A field's struct is copyable as it
declares, whatever its own fields. In the implicit copy initializer after
`__init__`, a field on a rejected cycle is the error at its place too.
:::

:::readable MojoGrimoire.Check.trivialTrait MojoGrimoire.Check.checkTrivialDestructor MojoGrimoire.Check.trivialMisfit (fingerprint := "14286141467160874503")
*Rule: register-passable structs.* A struct that declares
`TrivialRegisterPassable` is destroyed trivially, so it declares no
destructor, `__deinit__` or its older name `__del__`; and every field's
type is register-passable: $`\mathsf{Int}`, $`\mathsf{Bool}`,
$`\mathsf{None}`, or a struct that declares `TrivialRegisterPassable`
itself, whatever its own fields. A list, an array, whatever its
elements, and any other struct are not. A struct that breaks either rule
breaks its trait, `traitConformance`. A destructor is reported where the
struct's declaration is resolved, once its fields have distinct names and
no method has a field's name, and before the destructor's shape, the
types of the fields and the initializers; a field that is not
register-passable (`trivialMisfit`) is reported later in the
declaration's resolution (`resolveStruct`).
:::
