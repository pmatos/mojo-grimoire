import MojoGrimoire.Check.PointerPlaces
import MojoGrimoire.Check.Members
import MojoGrimoire.Check.Resolve

/-!
Types that name a pointer to any origin (#1822).

A pointer of the type `Pointer[T, MutUnsafeAnyOrigin]` may point to every
variable, and says so to whoever has it. A variable, a parameter and an
element may hold one, but no field that a struct declares: its values would
then keep every variable alive, wherever they go. A type parameter may
stand for such a type, since the struct declares no more than the
parameter: `Box[T]` with a field of the type `T` may hold what it is given.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the type `t` is that of a pointer that may point to any variable, or of a view that starts at one. -/
def pointsAnywhere (t : Ty) : Bool := t matches .listIter _ (.pointer _ .any) | .listIter _ (.held _ .any)

/-- Whether the type `t` names a pointer that may point to any variable. -/
def namesAny : Ty → Bool
  | .listIter t (.pointer _ o) | .listIter t (.held _ o) => o == .any || namesAny t
  | .struct s => (heldParts s).2.any (·.2 == .any)
  | .list t | .array t _ | .listIter t _ => namesAny t
  | _ => false

/-- Whether the name `s` of a type of the library spells such a pointer among its arguments, as in
`Dict[Int, Pointer[T, MutUnsafeAnyOrigin]]`. -/
def spellsAny (s : Name) : Bool := isAppliedName s && (s.splitOn "UnsafeAnyOrigin]").length > 1

/-- The type of the first of the members `ms` of the struct `sd` that is a field that no struct may declare, since it
names a pointer to any origin. The fields of an instance of a generic struct are those of the struct that declares
them. -/
def anyField (sd : StructDecl) (ms : List Member) : Option Ty :=
  if isAppliedName sd.name then none else
  ms.findSome? fun
    | .field i => (sd.fields[i]?.map (·.2)).filter fun t => namesAny t || (tyStructs t).any spellsAny
    | _ => none

/-- Checks that none of the members `ms` of the struct `sd` that stand before `m` is such a field (`anyField`): each
is checked at its place among the methods. -/
def checkFieldsBefore (sd : StructDecl) (ms : List Member) (m : Member) : Except CheckError Unit :=
  (anyField sd (ms.takeWhile (· != m))).elim (pure ()) (throw <| .invalidType ·)

end MojoGrimoire.Check
