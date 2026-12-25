import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Comptime.MadeStructs

/-!
Which constants a use makes a value of by itself (#1689): those of a type that is
copied implicitly.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The generic types of the library whose values no use copies by itself. -/
def explicitGenerics : List Name :=
  ["Dict", "StringDict", "Set", "Counter", "Deque", "LinkedList", "BinaryHeap"]

/-- Whether a value of the type `t` is made from a constant wherever the
constant is used, as far as `fuel` levels deep: one that a use may copy by itself. -/
def madeImplicitly (prog : Program) (t : Ty) (fuel : Nat := 100) : Bool :=
  match fuel with
  | 0 => true
  | n + 1 =>
    let holding (ps : FnParams) (r : Ty) : Bool := match appliedGeneric? r with
      | some g => !explicitGenerics.contains g &&
        ps.toList.all fun (_, _, t) => t matches .listIter .. || madeImplicitly prog t n
      | none => true
    match t with
    | .list _ | .array .. | .listIter .. => false
    | .struct s => match findStruct prog s with
      | some sd => sd.copying == .implicit
      | none => match writtenTy (.struct s) with
        | .fn ps r _ => holding ps r
        | _ => true
    | .fn ps r _ => holding ps r
    | _ => true

end MojoGrimoire.Comptime
