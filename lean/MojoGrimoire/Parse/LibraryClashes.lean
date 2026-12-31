import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Check.TypeMembers

/-!
Which names an extension of a type of the library may not give a member (#2503): those of the members of the type,
where these are all known, but a method may have the name of another.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A value's type of the library type `target`, by which its members are known. -/
def sampleOf? : Name → Option Ty
  | "List" => some (.list .int)
  | "Array" => some (.array .int 1)
  | "String" => some .string
  | "StringLiteral" => some (.str "")
  | _ => none

/-- The members of the library type `target` that a member of an extension of it may clash with, each with whether
it is a method: those named as one of the `members`, which tells whether that is a method too. A method clashes with none
but a field or a constant. -/
def libraryClashes (target : Name) (members : List (Name × Bool)) : List (Name × Bool) :=
  match sampleOf? target with
  | none => []
  | some t => members.filterMap fun (x, method) =>
    let held := (Check.libraryKind? t x).any fun k => k matches .field | .constant | .type
    if method then if held then some (x, false) else none
    else if (Check.libraryKind? t x).isSome || !(Check.libraryMethod t x).isEmpty then some (x, true) else none

end MojoGrimoire.Parse
