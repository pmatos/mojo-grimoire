import MojoGrimoire.Elab.Quick.Slots
import MojoGrimoire.Elab.OperationFacts

/-!
A reference operand keeps its whole group live while it is evaluated.
When the group includes a reference argument of the nested call, that
argument adds nothing to its operation. The proof uses the actual modes,
even for calls whose signatures do not match their arguments.
-/

namespace MojoGrimoire.Elab.Quick
open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

theorem left (a b : List Place) : a ⊆ union a b := fun _ h => mem_union_iff.mpr (.inl h)
theorem right (a b : List Place) : b ⊆ union a b := fun _ h => mem_union_iff.mpr (.inr h)

/-- The reference operands, added to the slots already live. -/
def retain (a : List Place) (ds : Inputs) :=
  (ds.filter (!·.2)).foldl (fun acc d => union acc d.1) a

theorem retain_eq (a : List Place) (ds : Inputs) :
    retain a ds = union a (retain [] ds) := by
  have aux (b : List Place) : retain (union a b) ds = union a (retain b ds) := by
    induction ds generalizing b with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨ps, _ | _⟩ := d
      · change retain (union (union a b) ps) ds = union a (retain (union b ps) ds)
        rw [union_group_places, ih]
      · exact ih b
  simpa [union] using aux []

theorem retained (a : List Place) (ds : Inputs) : a ⊆ retain a ds := by
  rw [retain_eq]; exact left _ _

/-- An operation keeps each of its direct reference operands live. -/
def Holds (ds : Inputs) (a : List Place) : Prop :=
  ∀ ps, (ps, false) ∈ ds → ps ⊆ a

theorem Holds.weaken {ds : Inputs} {a b : List Place} (h : Holds ds a) (ab : a ⊆ b) :
    Holds ds b := fun ps hp => (h ps hp).trans ab

theorem holds_retain (a : List Place) (ds : Inputs) : Holds ds (retain a ds) := by
  induction ds generalizing a with
  | nil => simp [Holds]
  | cons d ds ih =>
    obtain ⟨ps, _ | _⟩ := d
    · change Holds ((ps, false) :: ds) (retain (union a ps) ds)
      intro qs h
      rcases List.mem_cons.mp h with eq | mem
      · cases eq; exact (right _ _).trans (retained _ _)
      · exact ih _ qs mem
    · intro qs h
      exact ih a qs (by simpa using h)

theorem holds_drops (owned : List Place) (ds extra : Inputs) (a : List Place) :
    Holds ds (opDrops owned (ds ++ extra) a).2.2 := by
  have h : Holds ds (retain a (ds ++ extra)) :=
    fun ps hp => holds_retain a _ ps (List.mem_append_left _ hp)
  rw [retain_eq] at h
  exact h.weaken ((left _ _).trans (left _ _))

/-- Omit any reference group already live. All by-value operands stay
in order, including repeated occurrences. -/
inductive Trim (a : List Place) : Inputs → Inputs → Prop where
  | same (ds : Inputs) : Trim a ds ds
  | more {xs ys} (d : List Place × Bool) (tail : Trim a xs ys) : Trim a (d :: xs) (d :: ys)
  | skipGroup {xs ys ps} (live : ps ⊆ a) (tail : Trim a xs ys) : Trim a xs ((ps, false) :: ys)

variable {a : List Place} {xs ys : Inputs}

theorem Trim.prepend (h : Trim a xs ys) (ds : Inputs) : Trim a (ds ++ xs) (ds ++ ys) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact .more d ih

theorem Trim.values (h : Trim a xs ys) : xs.filter (·.2) = ys.filter (·.2) := by
  induction h <;> simp_all [List.filter_cons]

theorem Trim.refs (h : Trim a xs ys) (b : List Place) (hb : a ⊆ b) :
    retain b xs = retain b ys := by
  induction h generalizing b with
  | same => rfl
  | more d _ ih =>
    obtain ⟨ps, _ | _⟩ := d
    · exact ih (union b ps) (hb.trans (left _ _))
    · exact ih b hb
  | @skipGroup xs ys ps live _ ih =>
    change retain b xs = retain (union b ps) ys
    have none : ps.filter (!b.contains ·) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [hb (live hp)]
    rw [show union b ps = b by unfold union; rw [none, List.append_nil], ih b hb]

theorem Trim.drops (h : Trim a xs ys) (owned : List Place) :
    opDrops owned xs a = opDrops owned ys a := by
  have same := h.refs a (List.Subset.refl _)
  rw [retain_eq a xs, retain_eq a ys] at same
  have post : owned.filter (fun p => (retain [] xs).contains p && !a.contains p) =
      owned.filter (fun p => (retain [] ys).contains p && !a.contains p) := by
    refine List.filter_congr fun p _ => ?_
    have eq := congrArg (fun l : List Place => l.contains p) same
    simp only [contains_union] at eq
    cases ha : a.contains p
    · rw [ha, Bool.false_or, Bool.false_or] at eq
      rw [eq]
    · simp
  unfold retain at same post
  simp only [opDrops, same, post, h.values]

end MojoGrimoire.Elab.Quick
