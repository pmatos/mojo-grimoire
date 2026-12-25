import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Constants of the types of the library that hold values: a dictionary, a set,
a variant, a static tuple and a vector (#1689).

Such a constant is made again, where it is used, from the values that it
holds. A use of a constant runs no initializer, but one of these takes what it
holds as an argument, so it holds no value of a struct of the program here.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse

/-- Whether the value `v` is one of a struct that the program declares, or holds
one, as far as `n` levels deep. -/
def holdsOwn : Nat → Value → Bool
  | 0, _ => true
  | n + 1, .struct s fs => !isAppliedName s && !s.startsWith "StaticString" || fs.any (holdsOwn n ·.2)
  | n + 1, .list es _ => es.toList.any (holdsOwn n)
  | _, _ => false

/-- What a value of a type of the library holds: the values, each with its
type, and the expression that gives the whole from an expression for each. -/
structure LibraryParts where
  values : List (Value × Ty)
  whole : List Expr → Expr

/-- The entries of the hash table with the fields `fs`, a dictionary's or a set's, in the
order in which they were added. The list of them follows the table's slots. -/
def addedEntries? (fs : List (Name × Value)) : Option (List Value) := do
  let .list es _ ← fs.lookup entriesField | none
  let .list slots _ ← fs.lookup tableField | none
  let t := decodeTable (slots.toList.filterMap fun v => match settledInt v with
    | .int n => some n
    | _ => none)
  t.order.mapM fun i => es.toList[positionOf t i]?

/-- What the value with the fields `fs` of the library's type `t` holds, where
`written` is that type as a program writes it. -/
def libraryParts? (prog : Program) (written t : Ty) (fs : List (Name × Value)) : Option LibraryParts := do
  guard !(fs.any (holdsOwn 100 ·.2))
  let elements (field : Name) : Option (List Value) := match fs.lookup field with
    | some (.list es _) => some es.toList
    | _ => none
  let listed (u : Ty) (vs : List Value) : LibraryParts := ⟨vs.map (·, u), .list written⟩
  if let some (k, v) := dictTypes? prog t then
    let entries ← (← addedEntries? fs).mapM fun
      | .struct _ es => do pure (← es.lookup "key", ← es.lookup "value")
      | _ => none
    pure ⟨entries.map (·.1, k) ++ entries.map (·.2, v), fun es => .call dictOfCall (.list written [] :: es)⟩
  else if let some u := setType? prog t then pure (listed u (← addedEntries? fs))
  else if let some ts := variantTypes? prog t then
    let held := (fs.zip ts).filterMap fun ((_, v), u) => match v with
      | .list es _ => es.toList.head?.map (·, u)
      | _ => none
    pure ⟨held, .list written⟩
  else if let some (u, _) := staticTuple? prog t then pure (listed u (← elements lanesField))
  else
    let v ← t.vector?
    pure ⟨(← elements lanesField).map (·, .num v.lane), .call v.name⟩

end MojoGrimoire.Comptime
