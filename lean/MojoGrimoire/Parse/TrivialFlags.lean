import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Check.Members
import MojoGrimoire.Core.Tuple

/-!
Which copies, moves and destructions are trivial (#982): the flags
`__unsafe_is_trivially_copyable`, `__unsafe_is_trivially_movable` and
`__unsafe_is_trivially_deinitable` of a type.

A copy of a value is trivial when it copies the bytes alone: that of a number or
a `Bool`, and of an array or a struct all of whose parts have one, unless the
struct declares a copy initializer. A move is trivial likewise, also that of a
`String` or a list, and a destruction, unless the struct declares `__deinit__`. A literal of a
text, a view and a pointer have all three, and an `Atomic` the two that it can have.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the flag `m` (`triviallyFlags`) of the type `t` holds, where the type
has the flag and the model knows its parts. The number bounds how deep they
nest. -/
def triviallyFlag (prog : Program) (m : Name) : Nat → Ty → Option Bool
  | 0, _ => none
  | n + 1, t =>
    let moves := m == "__unsafe_is_trivially_movable"
    let atomic := if m == "__unsafe_is_trivially_copyable" then none else some true
    match t with
    | .num _ | .bool | .noneType | .str _ | .listIter _ (.view _) | .listIter _ (.held ..) | .listIter _ (.pointer ..) | .struct "StaticString[]" | .struct "NoneType[]" => some true
    | .string | .list _ => some moves
    | .array u _ => triviallyFlag prog m n u
    | .struct s => match findStruct prog s with
      | some sd => if genericOf? s == some "Atomic" then atomic else do
        guard (Name.isStructName s && !sd.trait && !sd.archetype && (fieldTy sd m).isNone && (implicitMembers sd).contains m)
        let own := if moves then sd.moveInit.isSome
          else if m == "__unsafe_is_trivially_copyable" then sd.copyInit.isSome else sd.deinit.isSome
        if own then some false else (← sd.fields.mapM fun (_, u) => triviallyFlag prog m n u).all id
      | none =>
        if genericOf? s == some "Atomic" then atomic
        else if s == "Error" || s == "List" then some moves
        else if ["DType", "Codepoint", "NoneType", "Slice", "StaticString"].contains s then some true else none
    | .fn us g _ => do
      let g ← appliedGeneric? g
      if ["Dict", "Set", "Deque"].contains g then return moves
      if g == "Atomic" then return ← atomic
      guard (["Optional", "Tuple", "Variant"].contains g)
      -- What holds a value of a struct asks for more than the struct does.
      (← us.toList.mapM fun (_, _, u) => do
        guard !(u matches .struct _)
        triviallyFlag prog m n u).all id
    | _ => none

end MojoGrimoire.Parse
