import VersoManual
import MojoGrimoire.Check.PointerValid
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When a pointer is valid" =>

:::moduleDocs
:::

A pointer is a reference that is kept in a value. Its type names every place
that it may point to, and each use of the pointer needs all of them.

:::readable MojoGrimoire.Core.OriginPart.shape MojoGrimoire.Check.originShapes
*Definition: the shapes of the targets.* The places of an origin are compared
with other places by their shapes, as the origins of a reference are.
:::

:::readable MojoGrimoire.Check.openTargets MojoGrimoire.Check.openStates
*Definition: targets that the caller gives.* What the pointer parameters of a
function point to has a value when the function starts. No name of the function
reaches it except through the pointers.
:::

:::readable MojoGrimoire.Check.requireFresh MojoGrimoire.Check.walksValues MojoGrimoire.Check.showsHoles MojoGrimoire.Check.requireTargets MojoGrimoire.Check.requirePointers MojoGrimoire.Check.readAgain
*Rule: the use of a pointer.* Every use of a pointer is a use of its targets,
even `p == p`.

- A change of a list invalidates the pointers to its elements. A later use of
  one is `invalidatedReference`.
- A pointer whose target was moved away is `uninitializedUse` when the use may
  reach the target, as any call that is given the pointer may, or when the target was an element of a list or memory that
  was given away. Otherwise,
  as in a copy of the pointer, it is `partiallyDestroyed`.
- Every use of an iterator may reach what it walks (`walksValues`), a copy of it too, and every use
  of a t-string or of a value that holds one may reach what its holes name (`showsHoles`).

A pointer that is given a new target is valid again.
:::

:::readable MojoGrimoire.Check.writtenTy? MojoGrimoire.Check.endUses MojoGrimoire.Check.requireWritten MojoGrimoire.Check.requireOwners
*Rule: a type that names a place with no value.* A value made with its type written out, `V[origin_of(a)](raw=1)` or
`V[origin_of(a)].make(1)`, needs `a` to hold a value, though nothing in the value leads there.

- Given to a call, it is `uninitializedUse` when `a` was moved away or never set.
- Stored in a variable, it is `partiallyDestroyed`.
- Thrown away, or when only one field of it is read, it uses `a` by its end alone: `partiallyDestroyed`, or no error
  when its struct is `TrivialRegisterPassable`.
:::

:::readable MojoGrimoire.Check.requireWhole
*Rule: a reference to a target.* `ref r = p[]` needs the whole target: when a
part of it was moved away, it is `partiallyDestroyed`, whichever part `r`
names.
:::

:::readable MojoGrimoire.Check.originIndexError MojoGrimoire.Check.signatureOriginError MojoGrimoire.Check.rejectOriginNames
*Rule: names in an origin.* A name in an origin must be in scope. In a
signature it must be a parameter or an origin parameter of the function. In a body, an origin parameter is in scope
when a parameter has a type with it, also one that leads to no place, such as a view that holds a number.
Otherwise it is `unknownVariable`. A variable written where an origin is
expected, as in `Pointer[Int, x]`, is `valueAsType`. An origin that does not fit `[o: MutOrigin]` is `typeMismatch`.
:::

```pins
MojoGrimoire.Core.OriginPart.shape 5541377572895701895

MojoGrimoire.Check.originShapes 13554539721301911640

MojoGrimoire.Check.openTargets 11474390461986921506

MojoGrimoire.Check.openStates 12250543975056026626

MojoGrimoire.Check.requireFresh 5211141056693598404

MojoGrimoire.Check.requireTargets 14222880165250772525

MojoGrimoire.Check.requirePointers 10691934638915890735

MojoGrimoire.Check.readAgain 9906333739913519397

MojoGrimoire.Check.requireWhole 15912223739056123103

MojoGrimoire.Check.signatureOriginError 933599738860200754

MojoGrimoire.Check.rejectOriginNames 8980610525885581251

MojoGrimoire.Check.originIndexError 10455486141502450013

MojoGrimoire.Check.walksValues 14168775318762598025

MojoGrimoire.Check.showsHoles 3016398925361167430

MojoGrimoire.Check.writtenTy? 13574112014638893190

MojoGrimoire.Check.endUses 12187490618996511394

MojoGrimoire.Check.requireWritten 6775800022592124934

MojoGrimoire.Check.requireOwners 15105939002821966789
```
