import MojoGrimoire.Core.Types

/-!
The index in an overloaded name and the wrapping of an integer, as a run
computes them. A run asks for both at nearly every step. Most names have no
index, which their last character tells, and most integers are small, so
that no power of two is needed. The theorems let the compiled code use
these functions in place of `overloadIndex` and `wrap`.
-/

namespace MojoGrimoire.Core

/-- `overloadIndex`, for a run: a name that ends in no digit has no index. -/
def quickIndex (n : Name) : Option Nat :=
  if n.back.isDigit then overloadIndex n else none

theorem overloadIndex_eq_none {n : Name} (h : n.back.isDigit = false) :
    overloadIndex n = none := by
  have empty : (n.drop ((baseName n).length + 1)).toString = "" := by
    apply String.toList_inj.1
    have : (n.drop ((baseName n).length + 1)).toString.toList =
        n.toList.drop ((baseName n).length + 1) := String.toList_copy_drop
    rw [this]
    apply List.drop_eq_nil_of_le
    rw [String.back_eq, String.back?_eq] at h
    unfold baseName
    rw [String.length_toList]
    rcases hr : n.toList.reverse with _ | ⟨c, r⟩
    · have : n.length = 0 := by
        rw [← String.length_toList, ← List.length_reverse, hr]; rfl
      omega
    · have last : n.toList.getLast? = some c := by rw [← List.head?_reverse, hr]; rfl
      have len : n.length = r.length + 1 := by
        rw [← String.length_toList, ← List.length_reverse, hr]; rfl
      rw [last, Option.getD_some] at h
      rw [List.dropWhile_cons, h]
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i heq
        injection heq with _ heq
        subst heq
        split <;> simp [len]
      · omega
  rw [overloadIndex, empty]
  simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList]

@[csimp] theorem overloadIndex_eq_quickIndex : overloadIndex = quickIndex := by
  funext n
  unfold quickIndex
  split
  · rfl
  · exact overloadIndex_eq_none (Bool.eq_false_iff.2 ‹_›)

/-- `baseName`, for a run: a name whose last character is no digit and no `$`
stays itself. -/
def quickBaseName (n : Name) : Name :=
  let c := n.back
  if c.isDigit || c == '$' then baseName n else n

@[csimp] theorem baseName_eq_quickBaseName : baseName = quickBaseName := by
  funext n
  unfold quickBaseName
  dsimp only
  split
  · rfl
  · rename_i h
    rw [Bool.or_eq_true, not_or, String.back_eq, String.back?_eq, ← List.head?_reverse] at h
    unfold baseName
    rcases hr : n.toList.reverse with _ | ⟨c, r⟩
    · rfl
    · simp only [hr, List.head?_cons, Option.getD_some, Bool.not_eq_true] at h
      rw [List.dropWhile_cons, h.1]
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i heq
        injection heq with e _
        simp [e] at h
      · rfl

/-- `wrap`, for a run: a small integer stays itself, and no power is
computed. -/
def quickWrap (n : Int) : Int :=
  if -0x80000000 ≤ n ∧ n < 0x80000000 then n
  else (n + 0x8000000000000000) % 0x10000000000000000 - 0x8000000000000000

@[csimp] theorem wrap_eq_quickWrap : wrap = quickWrap := by
  funext n
  unfold wrap quickWrap
  split <;> omega

end MojoGrimoire.Core
