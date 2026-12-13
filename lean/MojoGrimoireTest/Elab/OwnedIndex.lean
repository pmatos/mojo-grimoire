import MojoGrimoire.Elab.OwnedIndex

/-!
Count the owned-slot work for one sparse demand per slot (#971), and
for one request in reverse order for the whole list. The sparse cases
drop two slots, or extend the owned list as for a subscript and query a
temporary and an existing slot. Each index is built once.
The work of producing the requests and the rest of elaboration is common
to both sides and outside this count.
-/

namespace MojoGrimoireTest.Elab.OwnedIndex

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

private def x : Place := .var "x"
private def y : Place := .var "xy"
private def a : Place := .field x "a"
private def b : Place := .field x "b"
private def child : Place := .field a "inner"
private def tmp : Place := .var "%1"
private def missing : Place := .var "xz"

-- The prefix name x is also a complete root. A repeated request
-- selects both occurrences of a, exactly once each.
private def owned := [child, b, y, a, a, x]
private def index := (OwnedIndex.build owned).value
#guard (index.select []).value == []
#guard ((OwnedIndex.build []).value.select [x]).value == []
#guard (index.select [a, missing, b, a, y]).value == [b, y, a, a]
#guard (index.contains x).value && (index.contains y).value && !(index.contains missing).value
#guard (index.drops [child, a, b, y] (· == y)).value ==
  [.drop b, .dropIfPresent y, .drop a, .drop a]
#guard (index.drops [child, y, x, a]).value == [.drop y, .drop x]

-- A field of a parameter the body does not own precedes the fieldwise
-- slots of another parameter. An extension leaves those slots in order.
private def orphan : Place := .field (.var "self") "f"
private def fields := (OwnedIndex.build [orphan, b, a]).value
#guard ((fields.extend [tmp]).value.select [a, b, tmp, orphan]).value == [orphan, b, a, tmp]

-- Looking up x stops at the first occurrence in its bucket. Looking
-- for a scans the entire bucket to keep both occurrences. Repeating
-- that request adds four split visits and two pairs of comparisons.
#guard (index.contains x).work == 4 && (index.matchesOf a).work == 8
#guard (index.select [a, a]).work == 28
#guard (OwnedIndex.build owned).work == 29

-- Subscripts and transfers with identical split paths are distinct.
private def zero : Place := .index x (.int 0)
private def one : Place := .index x (.int 1)
private def paths := (OwnedIndex.build [zero, .transferred x, one, .transferred a]).value
#guard (paths.select [one, .transferred x, x, a]).value == [.transferred x, one]
#guard !(paths.contains x).value && (paths.contains zero).value && !(paths.contains a).value

-- Temporaries are tested against the original owned list. They retain
-- their order, even when two fresh ones coincide.
private def extended := (index.extend [tmp, a, missing, tmp]).value
#guard (extended.select [missing, tmp, a, x]).value == [a, a, x, tmp, missing, tmp]
#guard (extended.contains tmp).value && !(index.contains tmp).value
#guard (extended.drops [a, tmp, child, missing] (· == tmp)).value ==
  [.drop a, .drop a, .dropIfPresent tmp, .drop missing, .dropIfPresent tmp]

/-- Count every owned slot and every place comparison in the filter. -/
private def scanned (ps wanted : List Place) : Counted (List Place) :=
  Counted.filter (Counted.contains wanted) ps

private theorem scanned_value (ps wanted : List Place) :
    (scanned ps wanted).value = ps.filter wanted.contains := by
  simp only [scanned, Counted.filter_value, Counted.contains_value]

/-- Count the temporary union, including copying the owned prefix. -/
private def extendedByScan (ps temps : List Place) : Counted (List Place) :=
  let fresh := Counted.filter (fun p =>
    let hit := Counted.contains ps p
    ⟨!hit.value, hit.work⟩) temps
  let result := Counted.prepend fresh.value ps
  ⟨result.value, fresh.work + result.work⟩

private theorem extendedByScan_value (ps temps : List Place) :
    (extendedByScan ps temps).value = union ps temps := by
  simp only [extendedByScan, Counted.filter_value, Counted.contains_value, Counted.prepend_value, union]

private def slot (i : Nat) : Place := .var s!"x{i}"

private def ownedSlots (n : Nat) := (List.range n).map slot

/-- At each level request that level's variable and the previous one. -/
private def sparse (n : Nat) (indexed : Bool) : Nat :=
  let ps := ownedSlots n
  if indexed then
    let idx := OwnedIndex.build ps
    (List.range n).foldl (fun w i =>
      w + (idx.value.drops [slot i, slot (i - 1)]).work) idx.work
  else
    (List.range n).foldl (fun w i =>
      let chosen := scanned ps [slot i, slot (i - 1)]
      w + chosen.work + (OwnedIndex.emit chosen.value (fun _ => false)).work) 0

/-- A subscript extends the same base at each level, then looks up a
temporary and a slot of the body. -/
private def temporary (n : Nat) (indexed : Bool) : Nat :=
  let ps := ownedSlots n
  if indexed then
    let idx := OwnedIndex.build ps
    (List.range n).foldl (fun w i =>
      let ext := idx.value.extend [tmp]
      w + ext.work + (ext.value.contains tmp).work + (ext.value.contains (slot i)).work) idx.work
  else
    (List.range n).foldl (fun w i =>
      let ext := extendedByScan ps [tmp]
      w + ext.work + (Counted.contains ext.value tmp).work + (Counted.contains ext.value (slot i)).work) 0

/-- One large selection exercises the merges. No outer-slot pruning. -/
private def wide (n : Nat) (indexed : Bool) : Nat :=
  let ps := ownedSlots n
  if indexed then
    let idx := OwnedIndex.build ps
    idx.work + (idx.value.select ps.reverse).work
  else (scanned ps ps.reverse).work

private def scaling (name : String) (cost : Nat → Bool → Nat) : IO Unit := do
  let old := cost 400 false
  let doubled := cost 800 false
  let small := cost 400 true
  let large := cost 800 true
  unless old * 3 ≤ doubled && small > 0 && large < small * 3 && large < doubled do
    throw (IO.userError s!"{name}: old {old} → {doubled}, indexed {small} → {large}")

#eval do
  scaling "sparse destruction" sparse
  scaling "temporary ownership" temporary
  scaling "reverse order" wide

end MojoGrimoireTest.Elab.OwnedIndex
