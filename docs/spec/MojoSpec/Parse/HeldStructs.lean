import VersoManual
import MojoGrimoire.Parse.HeldStructs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.HeldStructs` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The syntax of the origins of a struct: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bracketParts MojoGrimoire.Parse.heldSlots MojoGrimoire.Parse.heldStructsOf (pin := MojoGrimoire.Parse.HeldSlot)
*Definition: structs with origin parameters.* A struct takes origins in the same
forms as a function, `struct V[o: Origin, q: MutOrigin]`, in any order with
parameters that are types or values, `struct V[T: Copyable, o: Origin, n: Int]`. A type can name the
struct before its declaration.
:::

:::readable MojoGrimoire.Parse.heldStructsIn
*Rule: a struct of the library with an origin.* `BorrowedFileDescriptor` has the parameter `origin: ImmOrigin`. A struct
of the program with this name hides it.
:::

```pins
MojoGrimoire.Parse.bracketParts 8222248803132596275

MojoGrimoire.Parse.heldSlots 15381476749665953923

MojoGrimoire.Parse.heldStructsOf 9179219115819924576

MojoGrimoire.Parse.HeldSlot 18408940516497586642

MojoGrimoire.Parse.heldStructsIn 17454925076891248534
```
