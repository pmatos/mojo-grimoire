import MojoGrimoire.Interp.AddressBook

/-!
Tests of the address book (#1903): how an entry is found, and which part of a
value lies at an offset. The offsets are those of `tests/sweep/layout/`.
-/

namespace MojoGrimoireTest.Interp.AddressBook

open MojoGrimoire.Core MojoGrimoire.Interp

private def struct (name : Name) (fields : List (Name × Ty)) : StructDecl :=
  ⟨name, fields, .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

private def u (k : IntKind) : Ty := .num (.int k)

/-- `Inner` has a gap of 7 bytes after its first field. -/
private def book : AddressBook := .ofStructs [
  struct "Inner" [("flag", .bool), ("n", .int)],
  struct "Outer" [("first", .struct "Inner"), ("small", u .uint16), ("parts", .array (u .uint32) 3)]]

/-! Entries of 1, 100 and 0 bytes start at multiples of 64, with room between them. -/

private def filled : AddressBook :=
  [1, 100, 0].foldl (fun b size => (b.add .int size ⟨0, []⟩ false).1) book

private def starts : List Nat := filled.entries.toList.map (·.start)

#guard starts.all (· % 64 == 0)
#guard starts.map filled.find == [some 0, some 1, some 2]
#guard starts.map (fun a => filled.find (a - 1)) == [none, none, none]
-- The end of an entry belongs to it, and the next address to none.
#guard (starts.zip [1, 100, 0]).map (fun (a, n) => filled.find (a + n)) == [some 0, some 1, some 2]
#guard (starts.zip [1, 100, 0]).map (fun (a, n) => filled.find (a + n + 1)) == [none, none, none]
#guard book.find firstAddress == none

/-! An entry at a chosen address is found there, and older memory goes on after
it. The entry 0 has 300 bytes from 1000 on, of which those from 1100 to 1200 were
given back, and the entry 1 lies there. -/

private def chosen : AddressBook :=
  let (b, i) := book.addAt 1000 .unknown 300 ⟨0, []⟩
  let b := { b with entries := b.entries.modify i ({ · with gaps := [(1100, 1200)] }) }
  ((b.addAt 1100 .unknown 100 ⟨1, []⟩).1.add .int 8 ⟨2, []⟩ false).1

#guard [999, 1000, 1099, 1100, 1199, 1200, 1300, 1301].map chosen.find ==
  [none, some 0, some 0, some 1, some 1, some 0, some 0, none]
#guard chosen.find firstAddress == some 2
#guard (chosen.within 1050 1150).map (·.1) == [0, 1]
#guard (chosen.within 1000 1300).map (·.1) == [0, 1]

/-! Which part of `Outer` starts at an offset depends on the wanted type. -/

private def path (wanted : Ty) (offset : Nat) : Option (List Step) := book.pathTo wanted 64 (.struct "Outer") offset

#guard path (.struct "Outer") 0 == some []
#guard path (.struct "Inner") 0 == some [.field "first"]
#guard path .bool 0 == some [.field "first", .field "flag"]
#guard path .int 8 == some [.field "first", .field "n"]
#guard path (u .uint16) 16 == some [.field "small"]
#guard path (u .uint32) 24 == some [.field "parts", .elem 1]
#guard path .int 1 == none
#guard path (u .uint8) 0 == none

/-! A window lists the numbers that its bytes belong to. -/

private def shown (wanted : Ty) (offset : Nat) : Option (List (List (Name ⊕ Nat) × Nat × Nat) × Bool) :=
  (book.window wanted (.struct "Outer") 64 offset).map fun w =>
    (w.pieces.map fun p => (p.path, p.skip, p.count), w.full)

#guard shown (u .uint8) 9 == some ([([.inl "first", .inl "n"], 1, 1)], true)
-- The gap after `flag` belongs to no number.
#guard shown (u .uint8) 1 == some ([], false)
#guard shown (u .uint64) 24 ==
  some ([([.inl "parts", .inr 1], 0, 4), ([.inl "parts", .inr 2], 0, 4)], true)
#guard shown (u .uint32) 22 ==
  some ([([.inl "parts", .inr 0], 2, 2), ([.inl "parts", .inr 1], 0, 2)], true)
#guard shown .string 0 == none

/-! The bits of a number say all of it. -/

private def minusTwo : Number := .int (.ofInt .int8 (-2))

#guard minusTwo.bits == 254
#guard Number.ofBits (.int .int8) 254 == minusTwo
#guard (Number.ofBits (.float .float32) 0x3FC00000).bits == 0x3FC00000
#guard (Number.ofBits (.int .uint8) 258).bits == 2

end MojoGrimoireTest.Interp.AddressBook
