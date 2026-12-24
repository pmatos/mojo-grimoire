import MojoGrimoire.Core.Vector

/-!
Tests of the types of vectors, the names of the operations on them, and what
moves their lanes and their bits (#1813).
-/

namespace MojoGrimoireTest.Core.Vector

open MojoGrimoire.Core

private def four : VectorTy := ⟨.int .int32, 4⟩

/-! # Names -/

#guard four.name == "SIMD[DType.int32, 4]"
#guard VectorTy.ofName? "SIMD[DType.int32, 4]" == some four
#guard VectorTy.ofName? "SIMD[DType.int32]" == none
#guard VectorTy.ofName? "SIMD[DType.word, 4]" == none
#guard four.ty == .struct "SIMD[DType.int32, 4]"
#guard (⟨.bool, 1⟩ : VectorTy).ty == .num .bool
#guard four.ty.vector? == some four && four.ty.lanes? == some four
#guard (Ty.num .bool).vector? == some ⟨.bool, 1⟩ && (Ty.num .bool).lanes? == none

-- The name of an operation tells all of it, as does that of every operation
-- with numbers in its brackets.
#guard [{ fn := "slice", args := [2], self := four, to := ⟨.int .int32, 2⟩ }, { fn := "shuffle", args := [3, -1], self := four },
    { fn := "__add__", self := four }].all fun (c : VectorCall) => VectorCall.ofName? c.name == some c
#guard VectorCall.ofName? "$simd$outside" == none

#guard isVectorMethod "slice[2, offset=1]" && isVectorMethod "eq" && !isVectorMethod "bitcast[DType.int8]"

/-! # The number of lanes -/

#guard [1, 2, 4, 64, 32768].all fun n => (⟨.bool, n⟩ : VectorTy).wellFormed
#guard [0, 3, 6, 65536].all fun n => !(⟨.bool, n⟩ : VectorTy).wellFormed

/-! # Moving lanes -/

#guard pickLanes [10, 20, 30, 40] [3, 0, 5, 1] == some [40, 10, 20, 20]
#guard pickLanes [10, 20] [0, -1] == none
#guard turnLanes [1, 2, 3, 4] 1 == [2, 3, 4, 1]
#guard turnLanes [1, 2, 3, 4] (-1) == [4, 1, 2, 3]
#guard turnLanes [1, 2, 3, 4] (-4) == [1, 2, 3, 4]
#guard moveLanes 0 [1, 2, 3, 4] 1 == [2, 3, 4, 0]
#guard moveLanes 0 [1, 2, 3, 4] (-3) == [0, 0, 0, 1]
#guard moveLanes 0 [1, 2, 3, 4] 4 == [0, 0, 0, 0]
#guard interleaveLanes [1, 2] [5, 6] == [1, 5, 2, 6]
#guard deinterleaveLanes [1, 5, 2, 6] == ([1, 2], [5, 6])
#guard putLanes [1, 2, 3, 4] [8, 9] 2 == [1, 2, 8, 9]

-- A reduction joins the two halves of the lanes, lane by lane, until few
-- enough are left.
private def joined (k : Nat) (xs : List String) : List String :=
  reduceLanes (m := Id) (fun x y => s!"({x}{y})") k xs.length xs

#guard joined 1 ["a", "b", "c", "d"] == ["((ac)(bd))"]
#guard joined 2 ["a", "b", "c", "d"] == ["(ac)", "(bd)"]
#guard joined 1 ["a"] == ["a"]

/-! # Bits -/

private def bytes (ns : List Int) : List Number := ns.map (.ofInt (.int .uint8))

#guard recastBits? (bytes [1, 2, 3, 4]) (.int .uint32) 1 == some [.ofInt (.int .uint32) 0x04030201]
#guard recastBits? [.ofInt (.int .uint32) 0x04030201] (.int .uint8) 4 == some (bytes [1, 2, 3, 4])
#guard recastBits? [.ofInt (.int .int16) (-2)] (.int .uint16) 1 == some [.ofInt (.int .uint16) 0xfffe]
#guard recastBits? [.bool true] (.int .uint8) 1 == none
#guard packTruths [true, false, true, true] == 13
#guard unsignedOf? 16 == some (.int .uint16) && unsignedOf? 4 == none

end MojoGrimoireTest.Core.Vector
