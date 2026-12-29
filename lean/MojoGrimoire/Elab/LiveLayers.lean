import MojoGrimoire.Elab.OwnedIndex
import MojoGrimoire.Elab.LiveHeld

/-!
An ordered live list with deferred removals. Each layer adds a group at
the front and hides older occurrences of its members and of killed slots.
Membership reads only the most recent mark for an exact place. When a
control edge needs the list, carry the hidden places through the layers
once. A group is filtered before hiding its members, preserving repeats.
-/

namespace MojoGrimoire.Elab.LiveLayers

open MojoGrimoire.Core MojoGrimoire.Check OwnedIndex

local instance : LawfulBEq Place :=
  {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- The first exact occurrence in a bucket decides. Distinct indices or
transfers at the same path can have different marks. -/
def first (p : Place) : List (Place × Nat) → Counted Bool
  | [] => ⟨false, 0⟩
  | (q, tag) :: rest =>
    if q == p then ⟨tag != 0, 1⟩ else
      let tail := first p rest
      ⟨tail.value, tail.work + 1⟩

def member (t : Roots) (p : Place) : Counted Bool :=
  let bucket := t.bucket false (key p)
  let hit := first p bucket.value
  ⟨hit.value, bucket.work + hit.work⟩

/-- Add one mark per occurrence. -/
def mark (t : Roots) (b : Bool) : List Place → Counted Roots
  | [] => ⟨t, 0⟩
  | p :: ps =>
    let next := t.put (p, if b then 1 else 0) (key p)
    let rest := mark next.value b ps
    ⟨rest.value, next.work + rest.work + 1⟩

theorem member_mark (t : Roots) (b : Bool) (ps : List Place) (p : Place) :
    (member (mark t b ps).value p).value =
      if ps.contains p then b else (member t p).value := by
  induction ps generalizing t with
  | nil => rfl
  | cons q qs ih =>
    simp only [mark, ih, List.contains_cons]
    simp only [member, Roots.bucket_put, Bool.false_eq_true, ite_false]
    by_cases h : q = p
    · subst q; cases b <;> simp [first]
    · cases qs.contains p <;> cases key p == key q <;> simp [first, h, Ne.symm h]

def empty : Roots := .node [] [] []

theorem member_empty (p : Place) : (member empty p).value = false := by
  simp only [member, empty, Roots.bucket_empty, first]

/-- Difference with a marked set. -/
def outside (t : Roots) (ps : List Place) : Counted (List Place) :=
  Counted.filter (fun p =>
    let hit := member t p
    ⟨!hit.value, hit.work⟩) ps

def Marks (t : Roots) (ps : List Place) : Prop :=
  ∀ p, (member t p).value = ps.contains p

theorem Marks.outside_eq {t : Roots} {ps : List Place} (h : Marks t ps) (xs : List Place) :
    (outside t xs).value = diff xs ps := by
  simp only [outside, Counted.filter_value, h _, diff]

theorem Marks.add {t : Roots} {ps : List Place} (h : Marks t ps) (xs : List Place) :
    Marks (mark t true xs).value (xs ++ ps) := by
  intro p
  simp only [member_mark, h p, List.contains_append]
  cases xs.contains p <;> rfl

/-- Each layer adds the uses in front of the surviving continuation. -/
inductive Layers where
  | endList
  | step (used killed : List Place) (rest : Layers)

def Layers.list : Layers → List Place
  | .endList => []
  | .step used killed rest => union used (diff rest.list killed)

/-- Realize a list without filtering a long continuation at every step. -/
def Layers.read (hidden : Roots) : Layers → Counted (List Place)
  | .endList => ⟨[], 0⟩
  | .step used killed rest =>
    let front := outside hidden used
    let one := mark hidden true used
    let both := mark one.value true killed
    let tail := rest.read both.value
    let out := Counted.prepend tail.value front.value
    ⟨out.value, front.work + one.work + both.work + tail.work + out.work + 1⟩

theorem Layers.read_eq (ls : Layers) {hidden : Roots} {ps : List Place} (h : Marks hidden ps) :
    (ls.read hidden).value = diff ls.list ps := by
  induction ls generalizing hidden ps with
  | endList => rfl
  | step used killed rest ih =>
    simp only [read, Counted.prepend_value, h.outside_eq, ih ((h.add used).add killed), list,
      diff, union, List.filter_append, List.filter_filter]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp only [List.contains_append]
    cases killed.contains p <;> cases used.contains p <;> cases ps.contains p <;> rfl

/-- A list and the last membership decision for each place. -/
structure Live where
  layers : Layers
  marks : Roots

def Live.Correct (a : Live) (ps : List Place) : Prop := a.layers.list = ps ∧ Marks a.marks ps

def Live.read (a : Live) : Counted (List Place) := a.layers.read empty

theorem Live.Correct.read_eq {a : Live} {ps : List Place} (h : a.Correct ps) :
    a.read.value = ps := by
  have he : Marks empty [] := member_empty
  simp [Live.read, Layers.read_eq _ he, h.1, diff]

def Live.step (a : Live) (used killed : List Place) : Counted Live :=
  let gone := mark a.marks false killed
  let added := mark gone.value true used
  ⟨⟨.step used killed a.layers, added.value⟩, gone.work + added.work + 1⟩

theorem Live.Correct.step {a : Live} {ps : List Place} (h : a.Correct ps)
    (used killed : List Place) :
    (a.step used killed).value.Correct (union used (diff ps killed)) := by
  refine ⟨by simp only [Live.step, Layers.list, h.1], fun p => ?_⟩
  simp only [Live.step, member_mark, h.2 p, contains_union, contains_diff]
  cases used.contains p <;> cases killed.contains p <;> simp

def start (ps : List Place) : Counted Live :=
  Live.step ⟨.endList, empty⟩ ps []

theorem start_correct (ps : List Place) : (start ps).value.Correct ps := by
  have h : Live.Correct ⟨.endList, empty⟩ [] := ⟨rfl, member_empty⟩
  simpa [start, diff, union] using h.step ps []

end MojoGrimoire.Elab.LiveLayers
