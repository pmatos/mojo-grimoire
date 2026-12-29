import MojoGrimoire.Elab.Counted
import MojoGrimoire.Elab.Operands

/-!
What dies at an operation, found among its operands (#971, #305).

The rule in `opDrops` tests every slot live once the operands are read
against the slots live after the operation. Only slots used by the
operands can die here. Testing just those slots lets the search skip
the owned list when none dies. The result preserves order and repetitions
(`OperandDeaths.drops_value`). The compiler uses this search for
`opDrops` by `opDrops_eq_found`.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

namespace OperandDeaths

/-- Keep `acc`, then each slot absent from it as often as it occurs in
the first operand that uses it by reference. Reuse the accumulator
when the operand contributes nothing. -/
def byRef (acc : List Place) : List (List Place × Bool) → Counted (List Place)
  | [] => ⟨acc, 0⟩
  | (_, true) :: rest =>
    let all := byRef acc rest
    ⟨all.value, all.work + 1⟩
  | (ps, false) :: rest =>
    let new := Counted.outside acc ps
    let next := if new.value.isEmpty then ⟨acc, 0⟩ else Counted.prepend new.value acc
    let all := byRef next.value rest
    ⟨all.value, new.work + next.work + all.work + 1⟩

/-- Move slots read by value to the end of `acc` in last-read order,
keeping every occurrence in the last operand that reads each by value. -/
def byVal (acc : List Place) : List (List Place × Bool) → Counted (List Place)
  | [] => ⟨acc, 0⟩
  | (_, false) :: rest =>
    let all := byVal acc rest
    ⟨all.value, all.work + 1⟩
  | (ps, true) :: rest =>
    let before := Counted.outside ps acc
    let next := Counted.prepend ps before.value
    let all := byVal next.value rest
    ⟨all.value, before.work + next.work + all.work + 1⟩

/-- `outerOnly`. -/
def outer (ps : List Place) : Counted (List Place) :=
  Counted.filter (fun q =>
    let held := Counted.any (fun p => ⟨belowPlace p q, 0⟩) ps
    ⟨!held.value, held.work⟩) ps

/-- `opDrops`, with the work of finding it: `ended` are the slots used by
reference that die, and `loaded` those used by value that die once the
operands are read. -/
def drops (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    Counted (List Place × List Place × List Place) :=
  let refs := byRef [] direct
  let vals := byVal [] direct
  let ended := Counted.outside after refs.value
  let read := Counted.outside after vals.value
  let loaded := Counted.outside ended.value read.value
  let found := refs.work + vals.work + ended.work + read.work + loaded.work
  if ended.value.isEmpty && loaded.value.isEmpty then ⟨([], [], after), found⟩ else
    let gone := Counted.prepend loaded.value ended.value
    let mine := Counted.filter (Counted.contains owned) loaded.value
    let pre := outer mine.value
    let last := if ended.value.isEmpty then ⟨[], 0⟩ else Counted.filter (Counted.contains ended.value) owned
    let post := outer last.value
    let live := Counted.prepend gone.value after
    let held := Counted.filter (fun q => Counted.any (fun p => ⟨belowPlace p q, 0⟩) gone.value) owned
    let parts := Counted.outside live.value held.value
    let all := if parts.value.isEmpty then live else Counted.prepend parts.value live.value
    ⟨(pre.value, post.value, all.value),
      found + gone.work + mine.work + pre.work + last.work + post.work + live.work + held.work + parts.work +
        (if parts.value.isEmpty then 0 else all.work)⟩

theorem byRef_value (acc : List Place) (direct : List (List Place × Bool)) :
    (byRef acc direct).value = (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) acc := by
  induction direct generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨ps, _ | _⟩ := d
    · have join : (if (Counted.outside acc ps).value.isEmpty then Counted.mk acc 0
          else Counted.prepend (Counted.outside acc ps).value acc).value = union acc ps := by
        simp only [Counted.outside_value, union]
        split
        · next h => rw [List.isEmpty_iff.mp h, List.append_nil]
        · exact Counted.prepend_value _ _
      simp only [byRef, ih, join]; rfl
    · simp only [byRef, ih]; rfl

theorem byVal_value (acc : List Place) (direct : List (List Place × Bool)) :
    (byVal acc direct).value = (direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) acc := by
  induction direct generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨ps, _ | _⟩ := d
    · simp only [byVal, ih]; rfl
    · have all : ps.filter (!(diff acc ps).contains ·) = ps :=
        List.filter_eq_self.mpr fun p hp => by simp [diff, List.mem_filter, hp]
      have next : union (diff acc ps) ps = diff acc ps ++ ps := by unfold union; rw [all]
      simp only [byVal, ih, Counted.prepend_value, Counted.outside_value]
      simp only [List.filter_cons, List.foldl_cons, ↓reduceIte, next]
      rfl

theorem outer_value (ps : List Place) : (outer ps).value = outerOnly ps := by
  simp only [outer, outerOnly, Counted.filter_value, Counted.any_value]

/-- *Theorem: what dies at an operation is among its operands.* The slots live
once the operands are read and not once the operation is done are those that
it uses by reference and not later, and those that it uses by value and
neither so nor later. -/
theorem dying_operands (after refs vals : List Place) :
    (union (union after refs) vals).filter (!after.contains ·) =
      refs.filter (!after.contains ·) ++ vals.filter (!(union after refs).contains ·) := by
  have none : after.filter (!after.contains ·) = [] := by simp
  simp only [union, List.filter_append, List.filter_filter]
  rw [none, List.nil_append]
  congr 1
  · exact List.filter_congr fun p _ => by simp
  · refine List.filter_congr fun p _ => ?_
    cases h : after.contains p <;> simp_all

/-- The search finds what `opDrops` does. -/
theorem drops_value (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    (drops owned direct after).value = opDrops owned direct after := by
  simp only [opDrops, dying_operands]
  simp only [drops, byRef_value, byVal_value, Counted.outside_value, outer_value, Counted.prepend_value,
    Counted.filter_value, Counted.contains_value, Counted.any_value]
  generalize (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) [] = refs
  generalize (direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) [] = vals
  have hl : (vals.filter (!after.contains ·)).filter
      (!(refs.filter (!after.contains ·)).contains ·) = vals.filter (!(union after refs).contains ·) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [union, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem,
      List.mem_append, List.mem_filter]
    grind
  have hr : owned.filter (fun x => refs.contains x && !after.contains x) =
      owned.filter (refs.filter (!after.contains ·)).contains :=
    List.filter_congr fun x _ => by apply Bool.eq_iff_iff.mpr; simp [List.mem_filter]
  have hv : vals.filter (fun x => owned.contains x && !(union after refs).contains x) =
      (vals.filter (!(union after refs).contains ·)).filter owned.contains := by
    rw [List.filter_filter]
  have hw : union (union after refs) vals =
      after ++ (refs.filter (!after.contains ·) ++ vals.filter (!(union after refs).contains ·)) := by
    simp only [union, List.append_assoc]
  rw [hl, hr, hv, hw]
  generalize refs.filter (!after.contains ·) = ended
  generalize vals.filter (!(union after refs).contains ·) = loaded
  have none : owned.filter ([] : List Place).contains = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
  have join (a b : List Place) : (if (b.filter (!a.contains ·)).isEmpty then a else a ++ b.filter (!a.contains ·)) =
      union a b := by
    unfold union; split
    · next h => rw [List.isEmpty_iff.mp h, List.append_nil]
    · rfl
  split
  · next h =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [none, union]
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      split
      · next h => rw [List.isEmpty_iff.mp h, none]
      · simp only [Counted.filter_value, Counted.contains_value]
    · simp only
      rw [← join]
      split <;> simp only [Counted.prepend_value]

end OperandDeaths

/-- `opDrops` by the search of the operands. -/
def opDropsFound (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    List Place × List Place × List Place :=
  (OperandDeaths.drops owned direct after).value

@[csimp] theorem opDrops_eq_found : opDrops = opDropsFound := by
  funext owned direct after
  exact (OperandDeaths.drops_value owned direct after).symm

end MojoGrimoire.Elab
