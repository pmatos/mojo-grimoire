import MojoGrimoire.Core.HashTable
import MojoGrimoire.Interp.HashCalls
import MojoGrimoire.Check.TableCalls

/-!
What the calls on hash tables and hashes give (#1770). A table is a list of
`Int`s: its number of slots, then for each slot whether it is free (0), was
emptied (1) or holds an entry (2), with the hash, and then the numbers of
the slots in the order in which their entries were added, some of them emptied since. The entries
themselves are in a list of their own, in the order of the slots, so an
entry is named by its position there.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The table `t` as `Int`s. -/
def encodeTable (t : HashTable Unit) : List Int :=
  let slot : HashSlot Unit → List Int
    | .free => [0, 0]
    | .removed => [1, 0]
    | .full h _ => [2, ofWord h]
  (t.size : Int) :: t.slots.toList.flatMap slot ++ t.order.map Int.ofNat

/-- The slots that the pairs of `Int`s `ns` give (`encodeTable`). -/
def decodeSlots : List Int → List (HashSlot Unit)
  | k :: h :: ns => (if k == 0 then .free else if k == 1 then .removed else .full (wordOf h) ()) :: decodeSlots ns
  | _ => []

/-- The table that the `Int`s stand for (`encodeTable`). -/
def decodeTable : List Int → HashTable Unit
  | [] => .empty
  | n :: ns => ⟨(decodeSlots (ns.take (2 * n.toNat))).toArray, (ns.drop (2 * n.toNat)).map (·.toNat)⟩

/-- The position in the list of the entries of the one in the slot `i`: how
many of the slots before it hold one. -/
def positionOf (t : HashTable Unit) (i : Nat) : Nat :=
  (t.slots.toList.take i).countP (·.entry?.isSome)

/-- The slot of the entry at the position `k` of the list of the entries. -/
def slotAt (t : HashTable Unit) (k : Nat) : Nat :=
  ((List.range t.size).filter fun i => (t.entry? i).isSome).getD k 0

/-- For each position of the entries of the table that is built again from
`t`, the position to take its entry from, in the list of those not yet
taken. -/
def movesOf (t : HashTable Unit) : List Nat :=
  let new := t.withRoom
  -- Both orders list the entries as they were added.
  let source := new.order.zip t.live
  let full := (List.range new.size).filter fun i => (new.entry? i).isSome
  let old := full.map fun i => positionOf t ((source.lookup i).getD 0)
  old.zipIdx.map fun (p, k) => p - (old.take k).countP (· < p)

/-- The value of the call `f` on a table or a hasher's state
(`MojoGrimoire.Check.tableSig`), of the arguments `args`. -/
def tableResult (f : Name) (args : List Value) : Option Value :=
  let ints (ns : List Int) : Value := .packed (ns.map .int)
  let table (vs : Storage Value) : HashTable Unit :=
    decodeTable (vs.toList.filterMap fun | .int n => some n | _ => none)
  match f, args.map settledInt with
  | "$tableNew", [.int n] => some (ints (encodeTable (.empty n.toNat)))
  | "$tableCrowded", [.list vs _] => some (.bool (7 * (table vs).size ≤ 8 * (table vs).slots.countP (!·.isFree)))
  | "$tableLoose", [.list vs _] => some (.bool (table vs).isLoose)
  | "$tablePacked", [.list vs _] => some (ints (encodeTable (table vs).packed))
  | "$tableRebuilt", [.list vs _] => some (ints (encodeTable (table vs).withRoom))
  | "$tableMoves", [.list vs _] => some (ints ((movesOf (table vs)).map Int.ofNat))
  | "$tableFind", [.list vs _, .int h, .int n] =>
    let t := table vs
    some (.int (((t.candidates (wordOf h))[n.toNat]?).elim (-1) fun (i, _) => positionOf t i))
  | "$tablePlace", [.list vs _, .int h] =>
    let t := (table vs).add (wordOf h) ()
    some (.int (positionOf t (t.order.getLastD 0)))
  | "$tableAdded", [.list vs _, .int h] => some (ints (encodeTable ((table vs).add (wordOf h) ())))
  | "$tableRemoved", [.list vs _, .int k] =>
    let t := table vs
    some (ints (encodeTable (t.remove (slotAt t k.toNat))))
  | "$tablePopped", [.list vs _, .int k] =>
    let t := table vs
    some (ints (encodeTable (t.popped (slotAt t k.toNat))))
  | "$tableCleared", [.list vs _] => some (ints (encodeTable (table vs).cleared))
  | "$tableAt", [.list vs _, .int k] =>
    let t := table vs
    some (.int (positionOf t (t.live.getD k.toNat 0)))
  | "$tableNext", [.list vs _, .int k] => some (.int ((table vs).nextPlace k.toNat))
  | "$tablePlaced", [.list vs _, .int k] =>
    let t := table vs
    some (.int (t.order[k.toNat]?.elim (-1) fun i => positionOf t i))
  | "$tableHash", [.list vs _, .int k] =>
    let t := table vs
    some (.int ((((t.slots[slotAt t k.toNat]?).bind fun | .full h _ => some (ofWord h) | _ => none).getD 0)))
  | "$keywordHash", [.string s] => some (.int (ofWord (Hasher.ofKeyword s)))
  | "$textIn", [.string a, .string b] => some (.bool (a.isEmpty || (b.splitOn a).length != 1))
  | _, _ => none

end MojoGrimoire.Interp
