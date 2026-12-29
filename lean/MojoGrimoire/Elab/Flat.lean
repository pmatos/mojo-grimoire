import MojoGrimoire.Elab.MustMembers
import MojoGrimoire.Elab.MustWrite
import MojoGrimoire.Elab.OwnedPaths

/-!
The writes that a statement without a block of its own can observe (#1004).
Only a defined proper part can ask whether the remaining statements replace
it, so only the answers for those parts matter to the statement
(`MojoGrimoire.Elab.LaterWrites`).
-/

namespace MojoGrimoire.Elab.Flat

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

/-- A statement without a child block. A child would inherit writes to
parts beyond those defined by the statement itself. -/
def simple : Stmt → Bool
  | .ifElse .. | .whileLoop .. => false
  | _ => true

/-- An initialized variable defines its parts. An assignment can reuse
the writes already found for its summary, unless it is through a reference.
If it writes nothing or just a whole variable, there is no proper part
to retain, so even the reference lookup is unnecessary. -/
def candidates (sl : Slots) (s : Stmt) (own : List Place) : Counted (List Place) :=
  match s with
  | .decl x _ (some _) => Counted.filter (fun q => ⟨(splitPlace q).1 == x, 0⟩) sl.parts
  | .assign p _ =>
    if own.isEmpty || (own.tail.isEmpty && (splitPlace p).2.isEmpty) then ⟨[], 0⟩ else
    let bound := Counted.bound sl.aliases (splitPlace p).1
    ⟨if bound.value then [] else own, bound.work⟩
  | _ => ⟨[], 0⟩

theorem candidates_cover (sl : Slots) (s : Stmt) (q : Place)
    (hq : q ∈ defs sl s) (part : (splitPlace q).2.isEmpty = false) :
    q ∈ (candidates sl s (OpenMust.stmt sl s).value).value := by
  cases s with
  | decl x t e =>
    cases e <;> simp only [defs, List.not_mem_nil, List.mem_cons] at hq
    rcases hq with rfl | h
    · contradiction
    · simpa only [candidates, Counted.filter_value, Slots.partsUnder] using h
  | assign p e =>
    simp only [defs, OpenMust.slot_value] at hq
    cases hb : (sl.aliases.lookup (splitPlace p).1).isSome <;>
      cases hs : (OpenMust.slot sl p).value <;> simp [hb, hs] at hq
    have need : ((sl.defines p).tail.isEmpty && (splitPlace p).2.isEmpty) = false := by
      simp only [Slots.defines, List.mem_cons] at hq
      rcases hq with rfl | mem
      · simp [part]
      · simp only [Slots.defines, List.tail_cons, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem),
          Bool.false_and]
    simp only [Slots.defines, List.tail_cons] at need
    simpa only [candidates, Counted.bound_value, hb, OpenMust.stmt, OpenMust.assignment, hs,
      Counted.filter_value, Slots.defines, List.isEmpty_cons, List.tail_cons, need, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] using hq
  | _ => simp [defs] at hq

open OwnedIndex

/-- Leave a boundary after the variable. Even a bare variable in the
parts list then belongs to the strict bucket of its name. -/
def path (p : Place) : Counted Path :=
  let s := spine p
  ⟨s.value.root :: "" :: s.value.fields.reverse, s.work⟩

theorem path_value (p : Place) :
    (path p).value = (splitPlace p).1 :: "" :: (splitPlace p).2 := by
  simp [path, spine_value]

theorem path_below (p q : Place) :
    ((path p).value != (path q).value && (path p).value.isPrefixOf (path q).value) =
      belowPlace p q := by
  rw [path_value, path_value]
  unfold belowPlace
  obtain ⟨x, a⟩ := splitPlace p
  obtain ⟨y, b⟩ := splitPlace q
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  grind

/-- Prepending from the end leaves every bucket in input order. The
position field is unused because each request reads just one bucket. -/
def build : List Place → Counted Roots
  | [] => ⟨.node [] [] [], 0⟩
  | p :: ps =>
    let tail := build ps
    let k := path p
    let added := tail.value.put (p, 0) k.value
    ⟨added.value, tail.work + k.work + added.work + 1⟩

/-- Read all strict descendants, preserving repeated occurrences. -/
def below (t : Roots) (k : Path) : Counted (List Place) :=
  let entries := t.bucket true k
  let result := entries.value.foldr (fun e acc =>
    Counted.mk (e.1 :: acc.value) (acc.work + 1)) (Counted.mk [] 0)
  ⟨result.value, entries.work + result.work⟩

theorem below_value (ps : List Place) (k : Path) :
    (below (build ps).value k).value =
      ps.filter fun q => k != (path q).value && k.isPrefixOf (path q).value := by
  induction ps with
  | nil => simp [below, build, Roots.bucket_empty]
  | cons p ps ih =>
    simp only [below, build, Roots.bucket_put, ite_true, List.filter_cons] at *
    split <;> simp only [List.foldr_cons, ih]

theorem below_name (ps : List Place) (x : Name) :
    (below (build ps).value [x]).value = ps.filter fun q => (splitPlace q).1 == x := by
  rw [below_value]
  refine List.filter_congr fun q _ => ?_
  have diff : ([x] != (splitPlace q).1 :: "" :: (splitPlace q).2) = true :=
    bne_iff_ne.mpr (by simp)
  rw [path_value, diff, Bool.true_and, List.isPrefixOf_cons_cons,
    List.isPrefixOf_nil_left, Bool.and_true, Bool.beq_comm]

/-- Membership needs only the head of the terminal bucket. Distinct
places with the same split path witness the same membership. -/
def present (t : Roots) (k : Path) : Counted Bool :=
  let entries := t.bucket false k
  ⟨!entries.value.isEmpty, entries.work + 1⟩

theorem present_value (ps : List Place) (p : Place) :
    (present (build ps).value (path p).value).value =
      ps.any fun q => splitPlace q == splitPlace p := by
  induction ps with
  | nil => simp [present, build, Roots.bucket_empty]
  | cons q ps ih =>
    have same : ((path p).value == (path q).value) = (splitPlace q == splitPlace p) := by
      rw [path_value, path_value]
      obtain ⟨x, a⟩ := splitPlace p
      obtain ⟨y, b⟩ := splitPlace q
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
      grind
    simp only [present, build, Roots.bucket_put, Bool.false_eq_true, ite_false, same,
      List.any_cons] at *
    cases h : (splitPlace q == splitPlace p) <;> simp [ih]

/-- Short lists or at most two simple statements need only bounded
direct searches. Never use the statement shortcut for a child block. -/
def prepare (ps : List Place) (b : List Stmt) : Counted (Option Roots) :=
  if (ps.drop 2).isEmpty || ((b.drop 2).isEmpty && b.all simple) then ⟨none, 0⟩ else
    let t := build ps
    ⟨some t.value, t.work⟩

def Valid (idx : Option Roots) (ps : List Place) : Prop :=
  ∀ t, idx = some t → t = (build ps).value

theorem prepare_valid (ps : List Place) (b : List Stmt) :
    Valid (prepare ps b).value ps := by
  unfold prepare Valid
  split <;> simp

/-- A declaration asks for one name. Other statements can reuse the
assignment result, including the test for an aliased name. -/
def select (idx : Option Roots) (sl : Slots) (s : Stmt) (own : List Place) : Counted (List Place) :=
  match idx, s with
  | some t, .decl x _ (some _) => below t [x]
  | _, _ => candidates sl s own

theorem select_value {idx : Option Roots} {sl : Slots} (h : Valid idx sl.parts)
    (s : Stmt) (own : List Place) :
    (select idx sl s own).value = (candidates sl s own).value := by
  cases idx with
  | none => rfl
  | some t =>
    rw [h t rfl]
    cases s with
    | decl x ty e => cases e <;> simp only [select, candidates, below_name, Counted.filter_value]
    | _ => rfl

/-- Reuse the target path for both the terminal test and the strict
descendants. Equal paths suffice here even for distinct places. -/
def slot (t : Roots) (sl : Slots) (p : Place) (k : Path) : Counted Bool :=
  OpenMust.slotWith p (Counted.bound sl.fieldwise (splitPlace p).1) fun _ => present t k

theorem slot_value (sl : Slots) (p : Place) :
    (slot (build sl.parts).value sl p (path p).value).value = (OpenMust.slot sl p).value := by
  simp only [slot, OpenMust.slot, OpenMust.slotWith, apply_ite Counted.value,
    present_value, Counted.any_value]

/-- A write includes the target itself once, then every strict
descendant in the order of the parts list. -/
def assignment (idx : Option Roots) (sl : Slots) (p : Place) : Counted (List Place) :=
  match idx with
  | none => OpenMust.assignment sl p
  | some t =>
    let k := path p
    let ok := slot t sl p k.value
    if ok.value then
      let parts := below t k.value
      ⟨p :: parts.value, k.work + ok.work + parts.work⟩
    else ⟨[], k.work + ok.work⟩

theorem assignment_value {idx : Option Roots} {sl : Slots} (h : Valid idx sl.parts) (p : Place) :
    (assignment idx sl p).value = (OpenMust.assignment sl p).value := by
  cases idx with
  | none => rfl
  | some t =>
    rw [h t rfl]
    simp only [assignment, slot_value, OpenMust.assignment]
    split <;> simp only [below_value, path_below, Counted.filter_value]

end MojoGrimoire.Elab.Flat
