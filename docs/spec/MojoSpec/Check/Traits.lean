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

:::moduleDocs
:::

The rules that the traits a struct declares set on its declaration, past
those of copying.

:::readable MojoGrimoire.Check.trivialTrait MojoGrimoire.Check.checkTrivialDestructor MojoGrimoire.Check.trivialMisfit
*Rule: register-passable structs.* A struct that declares
`TrivialRegisterPassable` is destroyed trivially, so it declares no
destructor, `__deinit__` or its older name `__del__`; and every field's
type is register-passable: $`\mathsf{Int}`, $`\mathsf{Bool}`,
$`\mathsf{None}`, a thin function type or a struct that declares `TrivialRegisterPassable`
itself, whatever its own fields. A list, an array, whatever its
elements, and any other struct are not. A struct that breaks either rule
breaks its trait, `traitConformance`. A destructor is reported where the
struct's declaration is resolved, once its fields have distinct names and
no method has a field's name (`checkFieldNames`), and before the destructor's shape, the
types of the fields and the initializers; a field that is not
register-passable (`trivialMisfit`) is reported later in the
declaration's resolution (`resolveStruct`).
:::

:::readable MojoGrimoire.Check.registerOrigin
*Definition: parameters whose origins are rejected after name resolution.*
A `mut` or `var` parameter cannot supply an origin if its type is used
by value, including a thin function type, or its struct declares
`RegisterPassable`. The latter also
rules out a `read` parameter. A `read` of a type used by value already
failed at the parameter's name. A `ref` argument supplies its origin
even for these types.
:::

```pins
MojoGrimoire.Check.trivialTrait 1174533198639013700

MojoGrimoire.Check.checkTrivialDestructor 3518386227136889094

MojoGrimoire.Check.trivialMisfit 4863030385582861251

MojoGrimoire.Check.registerOrigin 791353284762682341
```
