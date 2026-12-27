import MojoGrimoire.Core.Hash
import MojoGrimoire.Core.HashTable

/-!
The order in which the pinned Mojo destroys and copies the entries of a
dictionary with integer keys (#1770), after operations on it.
-/

namespace MojoGrimoireTest.Core.HashTable

open MojoGrimoire.Core

/-- The hash of an `Int`. -/
private def hashOf (k : Int) : UInt64 := (Hasher.number {} (.ofInt (.int .int) k)).finish

/-- A dictionary's table: `d[k] = v`, where `v` is the key as it is now. -/
private def store (t : HashTable (Int × Int)) (k v : Int) : HashTable (Int × Int) :=
  let t := t.withRoom
  match (t.candidates (hashOf k)).find? (·.2.1 == k) with
  | some (i, _) => t.replace i (k, v)
  | none => t.add (hashOf k) (k, v)

/-- `d.pop(k)`. -/
private def pop (t : HashTable (Int × Int)) (k : Int) : HashTable (Int × Int) :=
  match (t.candidates (hashOf k)).find? (·.2.1 == k) with
  | some (i, _) => t.remove i
  | none => t

/-- The table after the operations `ops`: `n` stores the key `n`, and
`-n - 1` pops it. -/
private def table (ops : List Int) (capacity : Nat := 0) : HashTable (Int × Int) :=
  ops.foldl (fun t n => if n < 0 then pop t (-n - 1) else store t n n) (.empty capacity)

private def keys (es : List (Int × Int)) : List Int := es.map (·.1)

private def upTo (n : Nat) : List Int := (List.range n).map Int.ofNat

/-- The order in which the keys die after `ops`. -/
private def after (ops : List Int) : List Int := keys (table ops).bySlot

-- Room for `n` entries: `Dict[Int, V](capacity=n)`.
#guard [0, 14, 15, 28, 29, 56, 57, 112, 113, 224, 225, 500].map HashTable.slotsFor ==
  [16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 512, 1024]

-- Copies are made in the order of the slots (`t_copy_order`).
#guard after (upTo 12) == [1, 2, 0, 7, 6, 10, 5, 4, 3, 9, 11, 8]

-- A copy keeps the slots, and the order of a loop is that of the stores
-- (`t_copy_layout`).
private def popped := table (upTo 20 ++ (upTo 12).map (-· - 1))

#guard keys popped.bySlot == [19, 15, 17, 13, 12, 14, 16, 18]
#guard keys popped.entries == [12, 13, 14, 15, 16, 17, 18, 19]
#guard Id.run (popped.mapSlots (m := Id) pure) == popped

-- A key stored again keeps its place, and one popped first goes last.
#guard keys (table [3, 1, 2, 3]).entries == [3, 1, 2]
#guard keys (table [3, 1, 2, -4, 3]).entries == [1, 2, 3]

-- A full table is built again even for a key that it has, and clearing it
-- keeps its size.
#guard (table (upTo 14)).size == 16
#guard (table (upTo 14 ++ [3])).size == 32
#guard (table (upTo 14 ++ [3])).cleared == .ofSize 32

-- A table that is built again at the same size settles the entries in its own slots
-- (`ts_dict14_6_1`, `ts_dict28_12_1`).
#guard after [
  20, 69, 16, -70, -21, 92, 74, -93, 77, -78, 12, 64, 25, 79, -13, 52, -26, 30, -80, 55, -17, 65, -56, 24] == [
  24, 74, 52, 64, 65, 30]

-- The order keeps the places of removed entries until an operation packs it, and `popitem`
-- takes out those behind the last entry.
#guard (table [1, 2, 3, -2]).order.length == 3
#guard (table [1, 2, 3, -2]).packed.order.length == 2
#guard (table [1, 2, 3, -2]).nextPlace 0 == 1
#guard (table [1, 2, 3, -2, -3, 4]).order.length == 2
#guard let t := table [1, 2, 3, -3]; (t.popped (t.live.getLastD 0)).order.length == 2

-- Random stores and pops (`t_ops`).
#guard after [
  22, 33, -34, 15, 10, -16, 24, 36, -11, -23, 24, -25, -37, 8, -9, 13, 10, 18, -14, 13, -14,
  -19, -11, 26, -27, 16, -17, 38, 38, 21, -22, 30, 11, -12, -31, 1, 22, 1, 26, -39, -27, -2,
  -23, 29, -30, 33, -34, 6, 23, 2, -7, -3, 21, -24, -22, 19, -20, 9, 19, 10, 5, 34, 2, -35, -11,
  -3, -6, -20, -10, 8, 36, 26, -37, -9, 18, -27, 29, 20, -30, -19, -21, 31, 11, -12, 35, 23,
  -36, 2, 23, 17, 16, 18, 21, 37, 30, 16, -17, -22, -38, -18] == [
  31, 2, 18, 30, 23]

#guard after [
  0, -1, 36, 34, -35, -37, 31, -32, 24, 10] == [
  24, 10]

#guard after [
  19, -20, 1, -2, 31, 9, -32, 28, -10, 25, -26, -29, 2, -3, 9, 18, -19, 38, 7, -10, -8, 33, -34,
  -39, 2, -3, 6, 34, -35, 27, 30, 24, -28, 29, 4, -7, 27, 30, 9, -10, 31, 34, -28, 3, -25, -31,
  1, -35, 25, 3, -30, -5, 8, 28, -9, -4, -2, -32, 4, -5, 25, 8, -26, -9, -29, 3, -4, 9, 32, -10,
  -33, 16, 18, 8, 23, -24, -9, -19, -17, 5, 32, 15, -33, -16, -6, 34, 3, 27, 14, 5, 31, 8, 24,
  -15, -32, 24, -25, 18, 27, 23] == [
  27, 8, 18, 23, 5, 3, 34]

#guard after [
  9, -10, 6, -7, 0, -1, 0, -1, 10, 0, -1, 9, 5, -11, -10, -6, 7, -8, 1, -2, 4, 0, -5, -1, 5, 11,
  -12, -6, 1, 5, -2, 2, -6, 10, -11, 11, -12, -3, 4, -5, 2, 2, 0, 6, 4, -3, -5, -1, -7, 1, 3, 7,
  -4, -2, 7, -8, 0, -1, 7, -8, 0, 3, -4, -1, 1, 1, -2, 9, -10, 9, -10, 7, -8, 8, 11, -12, 3, 2,
  -9, 4, 5, -4, -6, -5, 10, -3, -11, 0, 4, 1, -5, -1, 10, 2, 7, -2, 11, -11, 6, 5] == [
  2, 7, 11, 6, 5]

#guard after [
  8, 20, 4, 35, -9, -21, 27, 39, -40, -5] == [
  27, 35]

#guard after [
  38, 75, 9, 7, 67, 12, 38, 47, 17, 8, 72, 72, 7, 14, -10, -48, -13, 18, 33, -39, 49, -18, 75,
  56, 22, 72, -15, 1, 78, 5, -34, -6, 56, 28, 14, 75, -8, 38, 69, 8, 34, -39, -23, -76, 41, 63,
  19, 33, -2, 19, -9, 56, 50, -19, 21, 57, 44, 18, 72, 68, 27, 21, 32, 37, 25, -20, 66, -38, 11,
  14, 14, -57, 36, 74, -28, -12, -42, -51, 39, -22, 52, -34, -73, 64, 59, 28, 72, 13, 41, 9, 13,
  -64, -53, -14, 69, -29, -60, 54, -65, 17] == [
  39, 54, 41, 44, 18, 14, 74, 36, 69, 72, 34, 66, 68, 9, 17, 32, 49, 78, 57, 67, 25]

#guard after [
  1, 6, 3, -7, 15, 16, -17, 19, 19, -20] == [
  1, 15, 3]

#guard after [
  10, 17, 2, -18, -3, -11, 12, 3, 6, 12, 4, 0, 16, 8, 7, 13, 17, 14, 6, 8, 1, -14, 5, 3, 13, 4,
  5, -7, 3, 17, 10, 2, 11, -13, 11, 15, 18, 10, 17, 12, 14, 0, 9, -13, -19, 19, 2, 13, -11, 1,
  3, 2, 2, -20, 9, -9, 18, -3, 9, 18, 12, 3, -12, 2, 6, 3, 3, 15, 14, 1, 9, 14, 16, 16, 16, 14,
  6, 12, 3, -3, 1, 11, 18, -4, 9, -1, 1, -17, 9, 7, -16, 10, 16, 12, 19, 1, -10, 19, -19, 11] == [
  1, 19, 6, 17, 5, 10, 14, 12, 11, 7, 13, 4, 16]

#guard after [
  16, 17, -18, -17, 0, 30, 3, 35, -1, -31] == [
  3, 35]

#guard after [
  78, 17, 5, 8, 56, 15, 42, 55, 66, 43] == [
  43, 78, 42, 56, 17, 5, 15, 55, 66, 8]

end MojoGrimoireTest.Core.HashTable
