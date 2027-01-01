import VersoManual
import MojoGrimoire.Comptime.Lookups
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What looks up a member" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.noteStruct MojoGrimoire.Comptime.noteHead MojoGrimoire.Comptime.noteTypes MojoGrimoire.Comptime.noteBrackets MojoGrimoire.Comptime.lookedUp MojoGrimoire.Comptime.namedAt? MojoGrimoire.Comptime.convertsLiteral MojoGrimoire.Comptime.noteConversion MojoGrimoire.Comptime.noteLookups MojoGrimoire.Comptime.noteStatement
*Definition: lookups.* These look up a member of a struct: reading or assigning a field, naming a constant,
calling a method, a value or the struct itself, an operator, `in`, an in-place operator, moving a value into a variable with `^`, a condition, a `with`,
a subscript, and turning a value into the struct implicitly. A type that names a member, such as `Self.E` in a field,
does too. The parameters of the struct may be left open. Naming the type, passing a value on,
copying it implicitly and `print` do not.
:::

:::readable MojoGrimoire.Comptime.refuseCopy MojoGrimoire.Comptime.refuseCopies MojoGrimoire.Comptime.refuseKeys
*Rule: copies and keys.* Where only an extension makes a struct `ImplicitlyCopyable`, a body can copy its values
without `copy()` once the bound `A: ImplicitlyCopyable` would accept it. The same holds for the traits
that a key of a dictionary or an element of a set needs.
:::

:::readable MojoGrimoire.Comptime.refuseUnproven
*Rule: calls under an unknown condition.* A method of an extension that calls a method or an initializer of its own struct
is an error when the struct has a `where`, unless the method states that condition too. Reading a
field or a constant is no error.
:::

```pins

MojoGrimoire.Comptime.lookedUp 4587520855347574199

MojoGrimoire.Comptime.namedAt? 4198904222772739731

MojoGrimoire.Comptime.convertsLiteral 12126348351295610996

MojoGrimoire.Comptime.noteConversion 8675581195754727527

MojoGrimoire.Comptime.noteLookups 5450631836803283342

MojoGrimoire.Comptime.noteStatement 8952798055736419194

MojoGrimoire.Comptime.refuseCopy 13009895560950292541

MojoGrimoire.Comptime.refuseCopies 4588198515082552685

MojoGrimoire.Comptime.refuseKeys 13905828464584525080

MojoGrimoire.Comptime.refuseUnproven 5119187500995896986

```
