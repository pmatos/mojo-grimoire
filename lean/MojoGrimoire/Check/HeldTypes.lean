import MojoGrimoire.Check.TypeNames

/-!
What the values of a declared type hold: the elements of a tuple, the value of
an optional value and the values of a variant, each read from the declaration of
the type.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The types of the elements of the tuples of type `t`, if `t` is a type
of tuples that the program declares. -/
def tupleTypes? (prog : Program) (t : Ty) : Option (List Ty) :=
  match t with
  | .struct s => if isTupleName s then (findStruct prog s).map (·.fields.map (·.2)) else none
  | _ => none

/-- The type of what the optional values of type `t` hold, if `t` is a type
of them that the program declares. -/
def heldTy? (prog : Program) (t : Ty) : Option Ty :=
  match t with
  | .struct s => if isOptionalName s then
      match findStruct prog s with
      | some { fields := [(_, .list u)], .. } => some u
      | _ => none
    else none
  | _ => none

/-- The types of the values that the variants of the type `t` hold, if `t` is
a type of them that the program declares (#2059). -/
def variantTypes? (prog : Program) (t : Ty) : Option (List Ty) :=
  match t with
  | .struct s => if isVariantName s then
      (findStruct prog s).map fun sd => sd.fields.filterMap fun (_, t) => match t with
        | .list u => some u
        | _ => none
    else none
  | _ => none

end MojoGrimoire.Check
