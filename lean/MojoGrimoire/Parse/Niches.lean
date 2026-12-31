import MojoGrimoire.Check.Env
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.TypeLayout

/-!
The optional values that need no flag (#2509). -1 is the number of no file, so an optional value of one of the
library's types for such a number holds nothing where the number is -1, however it came to be that.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- How many patterns of the bytes of a value of the type `t` no value of the type has, as far as it matters here: 0, 1,
as for a pointer or the number of a file, or 2 for the many of a text, a list or a view. A tuple has those of
the element with the most. `table` holds the layouts of the structs `structs`, and `fuel` bounds how deep tuples nest. -/
def sparePatterns (structs : List StructDecl) (table : List (Name × TypeLayout)) : (fuel : Nat) → Ty → Nat
  | 0, _ => 0
  | fuel + 1, t =>
    match typeLayout table t with
    | some ⟨layout, true⟩ =>
      match (structs.find? (·.name == typeName t)).filter (isTupleName ·.name) with
      | some sd => (sd.fields.map (sparePatterns structs table fuel ·.2)).foldl max 0
      | none => if layout.size > 8 then 2 else 1
    | _ => 0

/-- The fields that lead from a value of the type `t` to the number that is -1 where an optional value of the type is
empty, if it has one. A tuple has that of the first of its elements with the most `sparePatterns`, unless these are of
another kind. `fuel` bounds how deep tuples nest. -/
def nicheOf? (structs : List StructDecl) (table : Thunk (List (Name × TypeLayout))) : (fuel : Nat) → Ty → Option (List Name)
  | fuel + 1, .struct s => do
    let sd ← structs.find? (·.name == heldStruct s)
    if holdsDescriptor sd then
      match sd.fields with
      | [("_value", .num _)] => return ["_value"]
      | [("_value", t)] => return "_value" :: (← nicheOf? structs table fuel t)
      | _ => none
    guard (isTupleName sd.name && structs.any holdsDescriptor)
    let patterns := sd.fields.map (sparePatterns structs table.get fuel ·.2)
    let ((f, t), _) ← (sd.fields.zip patterns).find? (·.2 == patterns.foldl max 1)
    return f :: (← nicheOf? structs table fuel t)
  | _, _ => none

/-- The test that the number to which the fields `niche` lead from the place `p` is not -1. -/
def isNumbered (p : Place) (niche : List Name) : Expr :=
  .binary .ne (.place (niche.foldl .field p)) (.num (.ofInt (.int .int32) (-1)))

/-- The name of the member of an optional value with such a number that gives what it holds as a list. -/
def heldList : Name := "$listed"

end MojoGrimoire.Parse
