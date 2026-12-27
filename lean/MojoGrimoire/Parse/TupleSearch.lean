import MojoGrimoire.Check.FunValue
import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.TextValues

/-!
Which values `in` can look for among the elements of a tuple (#1770, #1820).

A tuple can be searched for a value only when one of its elements has the type of the value.
The elements are asked in turn. The type of a view names what it shows, and whether two views
show the same is not known when the types are compared, so a view of something else must not
stand before the element that settles the question.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether values of the types `t` and `u` are compared when a tuple is searched: they are of one
type, whatever views in them show. -/
def searchedAlike (t u : Ty) : Bool :=
  let plain := mapOrigins fun _ _ => (.inferred, .open)
  viewsText (some t) && viewsText (some u) || plain t == plain u

/-- Whether a tuple with elements of the types `ts` can be searched for a value of the type `t`:
`none` when neither that nor the contrary is known, as for a type parameter and another type. -/
def searchable (prog : Program) (t : Ty) : List Ty → Option Bool
  | [] => some false
  | u :: ts => if u == t then some true
    else if searchedAlike u t || isTypeParameter prog t || isTypeParameter prog u then none else searchable prog t ts

/-- A tuple is searched for a value only when an element has its type. -/
theorem searchable_mem {prog : Program} {t : Ty} {ts : List Ty} (h : searchable prog t ts = some true) : ts.any (· == t) := by
  induction ts with
  | nil => simp [searchable] at h
  | cons u ts ih =>
    unfold searchable at h
    split at h
    · simp_all
    · split at h
      · simp at h
      · simp [ih h]

/-- The function that looks for `value` in the tuple `row` with elements of the types `ts`: it compares the
elements of the type `t`, whatever a view shows. -/
def tupleSearchSource (t : Ty) (ts : List Ty) : String :=
  "\ndef F(value: K, row: Row) -> Bool:\n" ++ String.join (ts.zipIdx.map fun (u, k) =>
    if searchedAlike u t then s!"    if row[{k}] == value:\n        return True\n" else "") ++ "    return False\n"

/-- The search for a value of the type `u` in a tuple of the type `t`, which `elements` gives with the types that they
are expected to have: a view is given as one that names what it shows. -/
def inTuple (prog : Program) (elements : List Ty → List (Expr × Option Ty)) (u t : Ty) : Option (Expr × Option Ty) := do
  let sought := match u with | .listIter u (.view _) => Ty.listIter u (.held .inferred .open) | u => u
  let [a, b] := elements [sought, t] | none
  let u := if isView u then a.2.getD u else u
  let args := [borrowedTransfer a.1, borrowedTransfer b.1]
  match searchable prog u ((tupleTypes? prog t).getD []) with
  | some true =>
    let f := if holdsPointer t || holdsPointer u then functionName searchFunction ((closedTypes [t, u]).map Print.tyText)
      else methodCallee (appliedName "Contains" [typeName t, Print.tyText u]) "$of" true
    pure (.call f args, some .bool)
  | known => pure (.call (unmetCallee known.isNone "__contains__") args, some .bool)

end MojoGrimoire.Parse
