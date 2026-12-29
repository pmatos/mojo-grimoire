import MojoGrimoire.Elab.OwnedIndex

/-!
Count the owned-slot work for one sparse demand per slot (#971), and
for one request in reverse order for the whole list. The sparse cases
drop two slots, or extend the owned list as for a subscript and query a
temporary and an existing slot. Other requests pick a sibling by its
exact name or the path above it. Each index is built once.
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

-- Each one-byte component costs one encoding visit, three digits
-- including the end marker, three edge tests and one path step.
-- Add one visit per constructor and one per field reversed.
#guard (index.contains x).work == 11 && (index.matchesOf a).work == 22
#guard (index.under [a]).work == 22 && (index.select [a, a]).work == 56
#guard (OwnedIndex.build owned).work == 204

-- Strict descendants exclude the queried path. Overlapping requests
-- select each position once, retaining both positions of repeated fields.
#guard (index.under []).value == [] && (index.under [child, missing]).value == []
#guard (index.under [a]).value == [child]
#guard (index.under [x, a, x]).value == [child, b, a, a]
private def repeated := (index.extend [child, .field b "leaf", .field b "leaf"]).value
#guard (repeated.under [b, a]).value == [child, .field b "leaf", .field b "leaf"]
#guard (index.under [b]).value == []
#guard (OwnedIndex.outer [child, b, child, a, a, y]).value == [b, a, a, y]
#guard (OwnedIndex.outer [child, a]).value == [a]

-- Subscripts and transfers with identical split paths are distinct.
private def zero : Place := .index x (.int 0)
private def one : Place := .index x (.int 1)
private def paths := (OwnedIndex.build [zero, .transferred x, one, .transferred a]).value
#guard (paths.select [one, .transferred x, x, a]).value == [.transferred x, one]
#guard !(paths.contains x).value && (paths.contains zero).value && !(paths.contains a).value

-- Truncating a path at an element leaves the entire place available
-- to exact queries. Transferred bases and dereferences can have children.
private def via : Place := .deref "x" (.call "get" [])
private def samePath : Place := .field zero "a"
private def nested : Place := .field (.transferred via) "a"
private def mixed := (OwnedIndex.build [samePath, nested, via, child, zero, a, child, x]).value
#guard (mixed.under [zero, via]).value == [nested, child, a, child]
#guard (mixed.under [nested, .transferred a]).value == [child, child]
#guard (mixed.select [via, nested, one, .transferred x]).value == [nested, via]
#guard !(mixed.contains (.deref "x" (.call "other" []))).value
#guard (mixed.contains samePath).value && !(mixed.contains (.field one "a")).value

-- Complete components distinguish a field with a dot from two steps,
-- even when names are empty or contain the character with code zero.
private def dotted : Place := .field x "a.inner"
private def empty : Place := .field a ""
private def nul : Place := .field a "\x00"
private def names := (OwnedIndex.build [empty, child, dotted, nul, .field x "ab", a]).value
#guard (names.under [a]).value == [empty, child, nul]
#guard (names.select [nul, dotted]).value == [dotted, nul]
#guard (names.under [empty, .field x "ab"]).value == []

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

/-- Many leaves share a root and outer field. Each query also adds
a fresh sibling, so extension must handle a miss under the same root. -/
private def sibling (i : Nat) : Place := .field a s!"f{i}"
private def leaf (i : Nat) : Place := .field (sibling i) "value"

private def siblings (n : Nat) (indexed : Bool) : Nat :=
  let ps := (List.range n).map leaf
  if indexed then
    let idx := OwnedIndex.build ps
    (List.range n).foldl (fun w i =>
      let ext := idx.value.extend [leaf (i + n)]
      w + ext.work + (ext.value.contains (leaf i)).work +
        (ext.value.select [leaf i, leaf (i + n)]).work) idx.work
  else
    (List.range n).foldl (fun w i =>
      let ext := extendedByScan ps [leaf (i + n)]
      w + ext.work + (Counted.contains ext.value (leaf i)).work +
        (scanned ext.value [leaf i, leaf (i + n)]).work) 0

/-- Count a scan for held parts, including its tests of the parents. -/
private def scannedUnder (ps parents : List Place) : Counted (List Place) :=
  Counted.filter (fun q => Counted.any (fun p => ⟨belowPlace p q, 0⟩) parents) ps

private theorem scannedUnder_value (ps parents : List Place) :
    (scannedUnder ps parents).value = ps.filter fun q => parents.any (belowPlace · q) := by
  simp only [scannedUnder, Counted.filter_value, Counted.any_value]

private def descendants (n : Nat) (indexed : Bool) : Nat :=
  let ps := (List.range n).map leaf
  if indexed then
    let idx := OwnedIndex.build ps
    (List.range n).foldl (fun w i => w + (idx.value.under [sibling i]).work) idx.work
  else
    (List.range n).foldl (fun w i => w + (scannedUnder ps [sibling i]).work) 0

/-- Many siblings die together. The old pruning searched all the slots
for an enclosing one at each leaf. -/
private def prune (n : Nat) (indexed : Bool) : Nat :=
  let ps := (List.range n).map sibling
  if indexed then (OwnedIndex.outer ps).work
  else
    (Counted.filter (fun q =>
      let hit := Counted.any (fun p => ⟨belowPlace p q, 0⟩) ps
      ⟨!hit.value, hit.work⟩) ps).work

private def scaling (name : String) (cost : Nat → Bool → Nat) (n := 400) : IO Unit := do
  let old := cost n false
  let doubled := cost (2 * n) false
  let small := cost n true
  let large := cost (2 * n) true
  unless old * 3 ≤ doubled && small > 0 && large < small * 3 && large < doubled do
    throw (IO.userError s!"{name}: old {old} → {doubled}, indexed {small} → {large}")

#eval do
  scaling "sparse destruction" sparse
  scaling "temporary ownership" temporary
  scaling "reverse order" wide
  -- Each comparison in these scans walks a nested field path.
  scaling "sibling ownership" siblings 128
  scaling "sibling descendants" descendants 128
  scaling "prune siblings" prune 128

-- A tuple index contributes its own field and stops the path beyond it.
-- A tuple being taken apart instead gives each element a separate path.
private def unpacked : Place := .var (ownedUnpack unpackName)
private def tuplePart (p : Place) : Place := .field (.field p "0") "member"
#guard OwnedIndex.key (tuplePart x) == ["x", "0"]
#guard OwnedIndex.key (tuplePart unpacked) == ["$unpack^", "0", "member"]
#guard OwnedIndex.key (.field (.transferred (.index a (.int 0))) "b") == ["x", "a"]
#guard (OwnedIndex.outer [zero, x, one, a, child, x]).value == [zero, x, one, x]
#guard (OwnedIndex.outer [child, child, a, b, a, one]).value == [one]
#guard (index.under [one, zero, x]).value == [child, b, a, a]
#guard (paths.select [one, zero, one, one]).value == [zero, one]
#guard (index.select [a, b, a, b, a]).value == [b, a, a]

private def chain (p : Place) (field : Name) (n : Nat) : Place :=
  (List.range n).foldl (fun q _ => .field q field) p

-- After a subscript every new field costs one visit, even though no
-- trie edge changes. Check the charge at each public lookup.
private def charged (n : Nat) : Bool :=
  let q := chain zero "f" n
  (OwnedIndex.countKey q).work == n + 2 &&
    (OwnedIndex.build [q]).work == (OwnedIndex.build [zero]).work + n &&
    (index.matchesOf q).work == (index.matchesOf zero).work + n &&
    (index.contains q).work == (index.contains zero).work + n &&
    (index.under [q]).work == (index.under [zero]).work + n &&
    (OwnedIndex.outer [q, a, x]).work == (OwnedIndex.outer [zero, a, x]).work + 2 * n

#guard charged 32

private def deep (root : Place) (name : Name) (n : Nat) : Nat :=
  let q := chain root name n
  let built := OwnedIndex.build [q]
  built.work + (built.value.contains q).work + (built.value.under [q]).work

-- The leading root holds all the remaining occurrences. There can be
-- many occurrences at one path, or distinct places at the same path.
private def repeatedParents (n : Nat) : Nat :=
  (OwnedIndex.outer (x :: (List.replicate n a ++ List.replicate n child))).work

private def indexedChildren (n : Nat) : Nat :=
  (OwnedIndex.outer (x :: (List.range n).map (fun i => .index a (.int (.ofNat i))))).work

private def repeatedRoots (n : Nat) : Nat :=
  let slots := OwnedIndex.build (List.replicate n child)
  (slots.value.under (List.replicate n x)).work

private def repeatedExact (n : Nat) : Nat :=
  let slots := OwnedIndex.build (List.replicate n x)
  (slots.value.select (List.replicate n x)).work

-- Consecutive one-character names in quoted identifiers used to make
-- every insert walk and copy all the earlier sibling edges.
private def unicodeFields (n : Nat) : Nat :=
  let ps := (List.range n).map fun i => Place.field x (String.singleton (Char.ofNat (0x4e00 + i)))
  (OwnedIndex.outer ps).work

private def doubling (name : String) (work : Nat → Nat) (n : Nat) : IO Unit := do
  let small := work n
  let large := work (2 * n)
  unless small > 0 && small < large && 2 * large < small * 5 do
    throw (IO.userError s!"{name}: {small} → {large}")

#eval do
  doubling "deep fields" (deep x "f") 64
  doubling "deep tuple parts" (deep unpacked "0") 64
  doubling "repeated parents" repeatedParents 256
  doubling "indexed children" indexedChildren 256
  doubling "repeated roots" repeatedRoots 256
  doubling "repeated exact requests" repeatedExact 256
  doubling "Unicode fields" unicodeFields 128

end MojoGrimoireTest.Elab.OwnedIndex
