import MojoGrimoire.Core.Slice

/-!
The slice that a method's name is, as a run finds it. A run asks at every
method call whether the method is a slice, and nearly none is. So a name
that does not end as a slice's does is none at once, and the names of all
slices are made only once. The theorems let the compiled code use these
functions in place of `sliceOf`, `storeOf` and `sliced`.
-/

namespace MojoGrimoire.Core

/-- Every slice under the name that `name` gives it. -/
def named (name : Slice → Name) : List (Name × Slice) := allSlices.map fun s => (name s, s)

/-- The names of every slice's getter, made once. -/
def getterNames : List (Name × Slice) := named Slice.name

/-- The names of every slice's setter, made once. -/
def setterNames : List (Name × Slice) := named Slice.storeName

/-- `sliceOf`, for a run. -/
def quickSliceOf (m : Name) : Option Slice :=
  if m.back == ']' then (getterNames.find? (·.1 == m)).map (·.2) else none

/-- `storeOf`, for a run. -/
def quickStoreOf (m : Name) : Option Slice :=
  if m.back == ']' then (setterNames.find? (·.1 == m)).map (·.2) else none

theorem find_named (name : Slice → Name) (m : Name) :
    ((named name).find? (·.1 == m)).map (·.2) = allSlices.find? (name · == m) := by
  unfold named
  induction allSlices with
  | nil => rfl
  | cons s l ih => cases h : name s == m <;> simp_all [Function.comp_def]

theorem back_marks (a : String) (s : Slice) : (a ++ s.marks).back = ']' := by
  have last : (a ++ s.marks).toList = (a ++ "[" ++ s.start.mark ++ ":" ++ s.stop.mark ++ ":" ++
      s.step.mark).toList ++ [']'] := by simp [Slice.marks]
  rw [String.back_eq, String.back?_eq, last, List.getLast?_concat]
  rfl

theorem find_eq_none {name : Slice → Name} {m : Name} (back : ∀ s, (name s).back = ']')
    (h : ¬(m.back == ']')) : allSlices.find? (name · == m) = none := by
  rw [List.find?_eq_none]
  intro s _ e
  rw [← eq_of_beq e, back] at h
  exact h rfl

@[csimp] theorem sliceOf_eq_quickSliceOf : sliceOf = quickSliceOf := by
  funext m
  unfold quickSliceOf
  split
  · exact (find_named _ m).symm
  · exact find_eq_none (back_marks _) ‹_›

@[csimp] theorem storeOf_eq_quickStoreOf : storeOf = quickStoreOf := by
  funext m
  unfold quickStoreOf
  split
  · exact (find_named _ m).symm
  · exact find_eq_none (back_marks _) ‹_›

/-- `sliced`, for a run. -/
def quickSliced (m : Name) : Option Slice := quickSliceOf m <|> quickStoreOf m

@[csimp] theorem sliced_eq_quickSliced : sliced = quickSliced := by
  funext m
  rw [sliced, quickSliced, sliceOf_eq_quickSliceOf, storeOf_eq_quickStoreOf]

end MojoGrimoire.Core
