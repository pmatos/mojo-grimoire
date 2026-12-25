import MojoGrimoireProofs.Soundness.Ended.StripStructs
import MojoGrimoireProofs.Soundness.Ended.Cells
import MojoGrimoireProofs.Soundness.Ended.Parts

/-!
The values of plain structs (`Whole`): copying, moving and ending one takes no
function of the program.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S : St} {v : Value} {q : Program}

theorem forM_first {α : Type} (x : α) (xs : List α) (f : α → EvalM Unit) : (x :: xs).forM f = (f x >>= fun _ => xs.forM f) := rfl

/-- A number or truth value as a variable keeps it, or a plain struct of such values. -/
inductive Whole (q : Program) : Value → Prop
  | leaf {v : Value} : Kept v → Whole q v
  | struct {c : Name} {sd : StructDecl} {fs : List (Name × Value)} : plainStruct q c = some sd → (∀ p ∈ fs, Whole q p.2) →
      Whole q (.struct c fs)

theorem fieldParts_whole {of : Ty → Option Parts} (all : ∀ {ty : Ty} {p : Parts} {v : Value}, of ty = some p → Fits p v → Whole q v) {c : Name} :
    ∀ {fields : List (Name × Ty)} {p : Parts} {v : Value}, fieldParts of c fields = some p → Fits p v →
      ∃ fs, v = .struct c fs ∧ ∀ p ∈ fs, Whole q p.2
  | [], _, _, k, fits => by
    cases k
    exact ⟨[], fits, by simp⟩
  | (f, ty) :: fields, _, _, k, fits => by
    rw [fieldParts] at k
    obtain ⟨a, ka, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨r, kr, rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨s, w, fs, rfl, fa, fr⟩ := fits
    obtain ⟨fs', e, whole⟩ := fieldParts_whole all kr fr
    cases e
    exact ⟨_, rfl, List.forall_mem_cons.mpr ⟨all ka fa, whole⟩⟩

theorem partsOf_whole : ∀ {n : Nat} {ty : Ty} {p : Parts} {v : Value}, partsOf q n ty = some p → Fits p v → Whole q v
  | 0, _, _, _, k, _ => by cases k
  | n + 1, ty, p, v, k, fits => by
    rw [partsOf.eq_def] at k
    simp only at k
    split at k
    · cases k; exact .leaf (by simpa [Fits] using fits)
    · cases k; exact .leaf (by simpa [Fits] using fits)
    · obtain ⟨sd, plain, k⟩ := Option.bind_eq_some_iff.mp k
      obtain ⟨fs, rfl, whole⟩ := fieldParts_whole partsOf_whole k fits
      exact .struct plain whole
    · cases k

theorem Whole.facts (w : Whole q v) : v.initialized = true ∧ v.empty = false ∧ v.narrow = v := by
  induction w with
  | leaf k => exact ⟨k.1.initialized, k.1.empty, k.2⟩
  | @struct c sd fs _ _ ih =>
    have fields : ∀ fs : List (Name × Value), (∀ p ∈ fs, p.2.initialized = true ∧ p.2.empty = false ∧ p.2.narrow = p.2) →
        Value.initializedFields fs = true ∧ (fs ≠ [] → Value.emptyFields fs = false) ∧ Value.narrowFields fs = fs := by
      intro fs
      induction fs with
      | nil => intro _; exact ⟨rfl, fun h => absurd rfl h, rfl⟩
      | cons p fs ih =>
        intro all
        obtain ⟨a, b, c⟩ := all p (.head _)
        obtain ⟨a', -, c'⟩ := ih fun p hp => all p (.tail _ hp)
        simp only [Value.initializedFields, Value.emptyFields, Value.narrowFields, a, b, c, a', c', Bool.and_self, Bool.false_and, implies_true,
          and_self]
    obtain ⟨a, b, c⟩ := fields fs ih
    refine ⟨by simp only [Value.initialized, a], ?_, by simp only [Value.narrow, c]⟩
    cases fs with
    | nil => rfl
    | cons p fs => simp only [Value.empty, b (by simp), Bool.and_false]

theorem destroy_struct {prog : Program} {c : Name} {sd : StructDecl} {fs : List (Name × Value)} (w : Whole q (.struct c fs))
    (plain : plainStruct prog c = some sd) (all : ∀ p ∈ fs, p.2.empty = false) (n : Nat) :
    Interp.destroy prog (n + 1) (.struct c fs) = nested 3 ((fs.map (·.2)).forM (Interp.destroy prog n)) := by
  obtain ⟨a, b, -⟩ := w.facts
  simp only [Interp.destroy, initialized_settled _ a, b, Bool.false_and, plain_data plain, (plain_parts plain).2.1, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  clear a b w
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    rw [forM_first, List.map_cons, forM_first, ih fun p hp => all p (.tail _ hp), ite_eq_right (by simp [all p (.head _)])]

theorem Whole.ownDestroy (w : Whole q v) : ∀ {s : St} (n : Nat), Own t (Interp.destroy q n v) s fun _ s' => s' = s := by
  induction w with
  | leaf k => exact fun n => k.1.ownDestroy q n
  | @struct c sd fs plain whole ih =>
    intro s n
    cases n with
    | zero => exact Own.fuel
    | succ n =>
      rw [destroy_struct (.struct plain whole) plain fun p hp => (whole p hp).facts.2.1]
      refine Own.nested 3 ?_
      clear whole
      induction fs with
      | nil => exact .pure rfl
      | cons p fs ih' =>
        rw [List.map_cons, forM_first]
        refine (ih p (.head _) n).and fun _ st e => ?_
        cases (congrArg St.store e : st = _)
        exact ih' fun p hp => ih p (.tail _ hp)

theorem Whole.detDestroy (w : Whole q v) : Det T (fun n => Interp.destroy (stripProgram q) n v) S () S := by
  induction w with
  | leaf k => exact k.1.detDestroy _
  | @struct c sd fs plain whole ih =>
    refine Det.succ ?_
    simp only [destroy_struct (.struct plain whole) (strip_plainStruct plain) fun p hp => (whole p hp).facts.2.1]
    refine Det.nested 3 ?_
    clear whole
    induction fs with
    | nil => exact Det.pure
    | cons p fs ih' =>
      simp only [List.map_cons, forM_first]
      exact (ih p (.head _)).bind (ih' fun p hp => ih p (.tail _ hp))

/-- What is left of a cell of a struct holds no value of its own. -/
theorem blank_struct {c : Name} {fs : List (Name × Value)} (is : isStruct (Value.blank (.struct c fs)) = false) :
    Plain (Value.blank (.struct c fs)) := by
  rw [Value.blank] at is ⊢
  split at is
  · rename_i e; rw [ite_eq_left e]; exact .inl rfl
  · cases is

/-- A store after the end of structs in cells from `k`. -/
structure Erased (k : Nat) (s s' : Array Value) : Prop where
  size : s'.size = s.size
  below : ∀ l, l < k → s'[l]? = s[l]?
  plain : (∀ (l : Nat) v, s[l]? = some v → isStruct v = false → Plain v) → ∀ (l : Nat) v, s'[l]? = some v → isStruct v = false → Plain v

theorem Erased.refl {k : Nat} {s : Array Value} : Erased k s s := ⟨rfl, fun _ _ => rfl, id⟩

theorem Erased.trans {k : Nat} {s s' s'' : Array Value} (a : Erased k s s') (b : Erased k s' s'') : Erased k s s'' :=
  ⟨b.size.trans a.size, fun l h => (b.below l h).trans (a.below l h), fun p => b.plain (a.plain p)⟩

theorem Erased.set {k : Nat} {s : Array Value} {l : Nat} {c : Name} {fs : List (Name × Value)} (le : k ≤ l) :
    Erased k s (s.set! l (Value.blank (.struct c fs))) := by
  refine ⟨by simp, fun j h => by rw [get_set, ite_eq_right (by omega)], fun p j v e is => ?_⟩
  rw [get_set] at e
  split at e
  · cases e; exact blank_struct is
  · exact p j v e is

/-- The cells `rs` made for new structs, from the cell `k` on. -/
def News (q : Program) (k : Nat) (s : Array Value) (rs : List Ref) : Prop :=
  rs.Pairwise (·.loc ≠ ·.loc) ∧ ∀ r ∈ rs, r.path = [] ∧ k ≤ r.loc ∧ ∃ v, s[r.loc]? = some v ∧ isStruct v = true ∧ Whole q v

theorem News.rest {k : Nat} {s : Array Value} {r : Ref} {rs : List Ref} {w : Value} (n : News q k s (r :: rs)) :
    News q k (s.set! r.loc w) rs := by
  obtain ⟨apart, all⟩ := n
  obtain ⟨no, apart⟩ := List.pairwise_cons.mp apart
  refine ⟨apart, fun r' hr => ?_⟩
  obtain ⟨p, le, v, cell, rest⟩ := all r' (.tail _ hr)
  exact ⟨p, le, v, by rw [get_set, ite_eq_right fun h => no r' hr h.1.symm]; exact cell, rest⟩

/-- Whether the end of the value `v` at `r` is left out is known before the run: the types that need no end and the
locations of lists do not change. -/
theorem sureKept (r : Ref) (v : Value) : ∃ b, Sure T (keepsBytes r v) S b S := by
  cases v with
  | struct s fs => exact ⟨S.book.arrays.contains r.loc && T.get.contains s, .ofStep fun _ => rfl⟩
  | _ => exact ⟨false, .ofStep fun _ => rfl⟩

theorem ownEndNews (n k : Nat) : ∀ {rs : List Ref} {s : St}, News q k s.store rs →
    Own t (rs.forM fun r => destroyRef r (destroy q n)) s fun _ s' => Erased k s.store s'.store
  | [], _, _ => .pure .refl
  | r :: rs, s, news => by
    obtain ⟨path, le, v, cell, is, whole⟩ := news.2 r (.head _)
    rw [forM_first]
    have one : Own t (destroyRef r (destroy q n)) s fun _ s' => s'.store = s.store ∨ s'.store = s.store.set! r.loc v.blank := by
      unfold destroyRef
      rw [whole_direct path]
      refine (detInspect path cell).own.and fun a st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      cases (congrArg St.store eq : st = _)
      simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false]
      obtain ⟨b, kept⟩ := sureKept (T := t) (S := s) r a
      refine kept.own.and fun b' st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      cases (congrArg St.store eq : st = _)
      cases b'
      · refine (detWrite path cell a.blank).own.and fun _ st eq => ?_
        have eq : st = s.store.set! r.loc a.blank := congrArg St.store eq.2
        exact (whole.ownDestroy n).weaken fun _ s' e => by rw [e]; exact .inr eq
      · exact .pure (.inl rfl)
    refine one.and fun _ st eq => ?_
    rcases (eq : st = _ ∨ st = _) with rfl | rfl
    · exact ownEndNews n k ⟨(List.pairwise_cons.mp news.1).2, fun r' hr => news.2 r' (.tail _ hr)⟩
    cases v with
    | struct c fs => exact (ownEndNews n k (s := { s with store := s.store.set! r.loc _ }) news.rest).weaken fun _ _ e => (Erased.set le).trans e
    | _ => cases is

theorem detEndNews (k : Nat) : ∀ {rs : List Ref} {S : St}, News q k S.store rs →
    ∃ st, Det T (fun n => rs.forM fun r => destroyRef r (destroy (stripProgram q) n)) S () { S with store := st } ∧ Erased k S.store st
  | [], S, _ => ⟨S.store, .pure, .refl⟩
  | r :: rs, S, news => by
    obtain ⟨path, le, v, cell, is, whole⟩ := news.2 r (.head _)
    obtain ⟨b, kept⟩ := sureKept (T := T) (S := S) r v
    cases b with
    | true =>
      have one : Det T (fun n => destroyRef r (destroy (stripProgram q) n)) S () S := by
        unfold destroyRef
        rw [whole_direct path]
        refine (detInspect path cell).det.bind ?_
        simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact kept.det.bind .pure
      obtain ⟨st, det, e⟩ := detEndNews k (S := S) ⟨(List.pairwise_cons.mp news.1).2, fun r' hr => news.2 r' (.tail _ hr)⟩
      exact ⟨st, by simp only [forM_first]; exact one.bind det, e⟩
    | false =>
    have one : Det T (fun n => destroyRef r (destroy (stripProgram q) n)) S () { S with store := S.store.set! r.loc v.blank } := by
      unfold destroyRef
      rw [whole_direct path]
      refine (detInspect path cell).det.bind ?_
      simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false]
      refine kept.det.bind ?_
      simp only [Bool.false_eq_true, ite_false]
      exact (detWrite path cell v.blank).det.bind whole.detDestroy
    obtain ⟨st, det, e⟩ := detEndNews k (S := { S with store := S.store.set! r.loc v.blank }) news.rest
    refine ⟨st, by simp only [forM_first]; exact one.bind det, ?_⟩
    cases v with
    | struct c fs => exact (Erased.set le).trans e
    | _ => cases is

end MojoGrimoire.Soundness.Ended
