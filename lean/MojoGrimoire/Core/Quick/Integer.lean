import MojoGrimoire.Core.Integer

/-!
Reading and forming a scalar integer, as a run does it. A number that is
the same in the signed and in the unsigned type of a width needs no power
of two. The theorems let the compiled code use these functions in place of
`ScalarInt.ofInt` and `ScalarInt.toInt`.
-/

namespace MojoGrimoire.Core

/-- Half the number of values of a type: a natural number below it is a
value of the type, with the same bits. -/
def IntKind.half : IntKind → Nat
  | .int8 | .uint8 | .cChar => 0x80
  | .int16 | .uint16 => 0x8000
  | .int32 | .uint32 => 0x80000000
  | .int64 | .uint64 | .int | .uint | .cLong | .cULong | .cLongLong | .cULongLong => 0x8000000000000000
  | .int128 | .uint128 => 0x80000000000000000000000000000000
  | .int256 | .uint256 | .param _ => 0x8000000000000000000000000000000000000000000000000000000000000000

theorem IntKind.two_mul_half (k : IntKind) : 2 * k.half = 2 ^ k.width := by
  have wide : 2 * IntKind.int256.half = 2 ^ IntKind.int256.width := rfl
  cases k with
  | param i => exact wide
  | _ => rfl

/-- `ScalarInt.ofInt`, for a run. -/
def quickOfInt (k : IntKind) (n : Int) : ScalarInt :=
  if h : 0 ≤ n ∧ n < k.half then
    ⟨k, .ofNatLT n.toNat (by have := k.two_mul_half; omega)⟩
  else ⟨k, BitVec.ofInt k.width n⟩

@[csimp] theorem ofInt_eq_quickOfInt : ScalarInt.ofInt = quickOfInt := by
  funext k n
  unfold ScalarInt.ofInt quickOfInt
  split
  · rename_i h
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := k.two_mul_half
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNatLT, Int.emod_eq_of_lt h.1 (by omega)]
  · rfl

/-- `ScalarInt.toInt`, for a run. -/
def quickToInt (x : ScalarInt) : Int :=
  if x.bits.toNat < x.kind.half then x.bits.toNat else x.toInt

@[csimp] theorem toInt_eq_quickToInt : ScalarInt.toInt = quickToInt := by
  funext x
  unfold quickToInt
  split
  · have := x.kind.two_mul_half
    unfold ScalarInt.toInt
    split
    · rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    · rfl
  · rfl

end MojoGrimoire.Core
