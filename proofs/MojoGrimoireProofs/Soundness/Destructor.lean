import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Soundness.DestroyPart
import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.StructValue

/-!
Destroying complete values whose structs may have destructors. A
destructor runs from a cell of its own, which holds the value. The results
assume that every destructor is safe with less fuel than the destruction
has, as the proofs about calls assume of functions: its body changes
nothing outside that cell (`SafeDestructors`). Under that assumption,
destroying a value changes no part of the store, whatever its destructors
print and allocate. The results hold for any
relation between types and complete values whose parts are complete too
(`Wholes`), and the whole values of the struct fragment are such a relation
(`WholeValue.wholes`). The drops that start the body of a destructor destroy fields
of `self`, each complete, and leave the others as they were.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- `W t v` relates types to complete values of the program `prog`: such a
value can be read all the way down; one of a struct type is a struct with
the declared fields, in order, each a complete value of its declared type;
and the elements of a list are complete values too. -/
structure Wholes (prog : Program) (W : Ty → Value → Prop) : Prop where
  initialized : ∀ {t v}, W t v → v.initialized = true
  struct : ∀ {s v}, W (.struct s) v → ∃ fs, v = .struct s fs
  fields : ∀ {t s fs}, W t (.struct s fs) → t = .struct s ∧ ∃ sd, Check.Declares prog s sd ∧
    fs.map Prod.fst = sd.fields.map Prod.fst ∧ ∀ x d, (x, d) ∈ fs.zip sd.fields → W d.2 x.2
  elems : ∀ {t es cap}, W t (.list es cap) → ∀ e ∈ es.toList, ∃ u, W u e

/-- Each field of a complete struct value is a complete value. -/
theorem Wholes.each {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {t : Ty} {s : Name}
    {fs : List (Name × Value)} (whole : W t (.struct s fs)) : ∀ x ∈ fs, ∃ u, W u x.2 := by
  obtain ⟨-, sd, -, names, typed⟩ := rel.fields whole
  intro x mem
  have same : fs.length = sd.fields.length := by simpa using congrArg List.length names
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  refine ⟨(sd.fields[i]'(same ▸ lt)).2, typed _ _ ?_⟩
  exact List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip, ← same] using lt, by simp⟩

/-- The variables that a destructor starts with: `self`, in the cell `loc`,
which the destructor does not own as a whole. -/
def selfEnv (s : Name) (loc : Nat) : Env := [("self", ⟨⟨loc, []⟩, false, .struct s, false, some .deinit⟩)]

/-- Every destructor of `prog` is safe to run at each fuel below `fuel`:
from a complete value of its struct in `self`'s cell, its body runs and
changes no part of the store but those of that cell. -/
def SafeDestructors (prog : Program) (W : Ty → Value → Prop) (fuel : Nat) : Prop :=
  ∀ s sd body, Check.Declares prog s sd → sd.deinit = some body → ∀ n < fuel,
    ∀ (m : Machine) (loc : Nat) (v : Value), m.store[loc]? = some v → W (.struct s) v →
      Executes (runBody prog n false (selfEnv s loc) body) m
        (fun _ store => Spares [⟨loc, []⟩] m.store store)

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeDestructors.mono {prog : Program} {W : Ty → Value → Prop} {fuel k : Nat}
    (safe : SafeDestructors prog W fuel) (le : k ≤ fuel) : SafeDestructors prog W k :=
  fun s sd body found deinit n lt => safe s sd body found deinit n (Nat.lt_of_lt_of_le lt le)

/-- A program with no `__deinit__` has only safe destructors. -/
theorem SafeDestructors.none {prog : Program} (no : ∀ sd ∈ prog.structs, sd.deinit = none)
    (W : Ty → Value → Prop) (fuel : Nat) : SafeDestructors prog W fuel := by
  intro s sd body found deinit
  rw [no sd found.mem] at deinit
  cases deinit

/-- If the intermediate store spares the original and the next step
changes only newly allocated places, the final store spares the original. -/
theorem Spares.afterFresh {old middle new : Array Value} {rs : List Ref}
    (first : Spares [] old middle) (second : Spares rs middle new)
    (fresh : ∀ r ∈ rs, old.size ≤ r.loc) : Spares [] old new := by
  refine ⟨Nat.le_trans first.size second.size, fun q w part _ =>
    second.parts q w (first.parts q w part (by simp)) ?_⟩
  intro r mem
  obtain ⟨v, slot, _⟩ := Option.bind_eq_some_iff.mp part
  have inside := (getElem?_eq_some_iff.mp slot).choose
  exact .inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le inside (fresh r mem)))

/-- A change to a cell just allocated preserves the store from before the allocation. -/
theorem Spares.fresh {store new : Array Value} {w : Value}
    (h : Spares [⟨store.size, []⟩] (store.push w) new) : Spares [] store new :=
  (Spares.push store w).afterFresh h (by simp)

/-- Destroying values in order is safe when destroying each is. -/
theorem destroyValues {α : Type} {act : α → EvalM Unit} : ∀ (xs : List α) (m : Machine),
    (∀ x ∈ xs, ∀ s : Machine, Executes (act x) s (fun _ store => Spares [] s.store store)) →
    Executes (xs.forM act) m (fun _ store => Spares [] m.store store)
  | [], _, _ => Executes.pure (Spares.refl _ _)
  | x :: xs, m, each => by
    rw [List.forM]
    exact (each x (.head _) m).bind fun _ s first =>
      (destroyValues xs s fun y mem => each y (.tail _ mem)).weaken fun _ _ rest => first.trans rest

/-- Destroying the elements of a list in order is safe when destroying each
is. -/
theorem destroyElems {act : Value → EvalM Unit} (es : Storage Value) (m : Machine)
    (each : ∀ e ∈ es.toList, ∀ s : Machine, Executes (act e) s (fun _ store => Spares [] s.store store)) :
    Executes (es.forM act) m (fun _ store => Spares [] m.store store) := by
  have elems : ∀ i < es.length, es.elem i ∈ es.toList := fun i lt => by
    rw [Storage.toList_eq]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr lt, rfl⟩
  obtain ⟨steps, whole, done, next⟩ := forM_steps es.length fun i _ => act (es.elem i)
  have all : ∀ k (le : k ≤ es.length) (s : Machine),
      Executes (steps k le) s (fun _ store => Spares [] s.store store) := by
    intro k
    induction k with
    | zero => intro _ s; rw [done]; exact Executes.pure (Spares.refl _ _)
    | succ k ih =>
      intro lt s
      rw [next k lt]
      exact (each _ (elems _ (by omega)) s).bind fun _ s' first =>
        (ih (Nat.le_of_lt lt) s').weaken fun _ _ rest => first.trans rest
  unfold Storage.forM
  rw [whole]
  exact all _ _ m

/-- Ending the elements of a list is safe when destroying each is, also where
the end of the first stands for all. -/
theorem destroyEnds {act : Value → EvalM Unit} (es : Storage Value) (m : Machine)
    (each : ∀ e ∈ es.toList, ∀ s : Machine, Executes (act e) s (fun _ store => Spares [] s.store store)) :
    Executes (endElements act es) m (fun _ store => Spares [] m.store store) := by
  unfold endElements
  split
  · next quick =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Storage.isEmpty, beq_eq_false_iff_ne] at quick
    refine each _ ?_ m
    rw [Storage.toList_eq]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.pos_of_ne_zero quick.1.2), rfl⟩
  · exact destroyElems es m each

/-- Destroying a complete value is safe at a fuel when every destructor is
safe with less, and changes no part of the store, whatever the destructors
it runs print and allocate. -/
theorem destroyComplete {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) :
    ∀ (fuel : Nat), SafeDestructors prog W fuel → ∀ {t : Ty} {v : Value}, W t v →
      Destroys (destroy prog fuel) v := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ t v whole
    exact ⟨initialized_present (rel.initialized whole), fun s => by rw [destroy]; exact Executes.out _ _⟩
  | succ n ih =>
    intro safe t v whole
    have present := initialized_present (rel.initialized whole)
    refine ⟨present, fun m => ?_⟩
    have inner {u w} (h : W u w) := ih (safe.mono (Nat.le_succ n)) h
    simp only [destroy, present, Bool.false_and, Bool.false_eq_true, ite_false]
    refine Executes.nested 3 ?_
    cases v with
    | struct s' fs =>
      obtain ⟨rfl, sd, found, -, -⟩ := rel.fields whole
      simp only [initialized_settled _ (rel.initialized whole), Check.dataStruct_found found.found, Bool.true_or, ite_true]
      cases deinit : sd.deinit with
      | none =>
        exact destroyValues (act := fun x => do unless x.2.empty do destroy prog n x.2) fs m fun x mem => by
          obtain ⟨_, h⟩ := rel.each whole x mem
          simp only [initialized_present (rel.initialized h), Bool.false_eq_true, ite_false]
          exact (inner h).2
      | some body =>
        refine Executes.bind (q := fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push (.struct s' fs))
          (fun _ writable => ⟨⟨rfl, rfl, writable⟩, rfl, rfl⟩) ?_
        rintro _ state ⟨rfl, pushed⟩
        have body := safe s' sd body found deinit n (Nat.lt_succ_self n) state m.store.size _
          (by rw [pushed]; exact Array.getElem?_push_size) whole
        exact body.bind fun _ _ h => Executes.pure (Spares.fresh (pushed ▸ h))
    | list es cap => exact destroyEnds es m fun e mem => let ⟨_, h⟩ := rel.elems whole e mem; (inner h).2
    | _ => exact Executes.pure (Spares.refl _ _)

/-- Whole fields carry the declared names in order and pair each value
with its declared type. -/
theorem WholeFields.layout {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → fs.map Prod.fst = ds.map Prod.fst ∧
      ∀ x d, (x, d) ∈ fs.zip ds → WholeValue prog d.2 x.2
  | _, _, .nil => by simp
  | _, _, .cons head tail => by
    have ih := WholeFields.layout tail
    refine ⟨by simp [ih.1], fun x d mem => ?_⟩
    rcases List.mem_cons.mp mem with entry | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj entry
      exact head
    · exact ih.2 x d rest

/-- The struct fragment's whole values satisfy the value interface used by
destructor safety. Their declared fields are kept in order and each field
is whole. -/
theorem WholeValue.wholes (prog : Program) : Wholes prog (WholeValue prog) where
  initialized := WholeValue.initialized
  struct := by
    intro s v whole
    cases whole with
    | scalar typed => cases typed
    | struct => exact ⟨_, rfl⟩
  fields := by
    intro t s fs whole
    cases whole with
    | scalar typed => cases typed
    | struct found fields => exact ⟨rfl, _, found, fields.layout⟩
  elems := by
    intro t es cap whole
    cases whole with
    | scalar typed => cases typed

/-- Destroying a whole value preserves the existing store when destructors
are safe at smaller fuel. The destructor can allocate private temporary cells. -/
theorem WholeValue.destroys {prog : Program} {t : Ty} {v : Value}
    (whole : WholeValue prog t v) (fuel : Nat) (destructors : SafeDestructors prog (WholeValue prog) fuel) :
    Destroys (destroy prog fuel) v :=
  destroyComplete (WholeValue.wholes prog) fuel destructors whole

/-- Dropping a whole value clears its place and spares every part of the
store apart from that place. -/
theorem WholeValue.destroyRef {prog : Program} {t : Ty} {v : Value} {m : Machine} {r : Ref}
    (whole : WholeValue prog t v) (only : FieldsOnly r.path) (part : partAt m.store r = some v) (fuel : Nat)
    (destructors : SafeDestructors prog (WholeValue prog) fuel) (ifPresent : Bool) :
    Executes (Interp.destroyRef r (destroy prog fuel) ifPresent) m
      (fun _ store => Cleared [r] m.store store) :=
  destroyDue ⟨only, v, part, .inl (whole.destroys fuel destructors)⟩

/-- Destroying a temporary preserves the original caller store, even when
the call or destructor allocates more cells. -/
theorem WholeValue.destroyTemporary {prog : Program} {t : Ty} {v : Value}
    {original : Array Value} {m : Machine} {r : Ref} (whole : WholeValue prog t v)
    (only : FieldsOnly r.path) (part : partAt m.store r = some v) (caller : Spares [] original m.store)
    (temporary : original.size ≤ r.loc) (fuel : Nat)
    (destructors : SafeDestructors prog (WholeValue prog) fuel) :
    Executes (Interp.destroyRef r (destroy prog fuel) false) m
      (fun _ store => Cleared [r] m.store store ∧ Spares [] original store) := by
  refine (whole.destroyRef only part fuel destructors false).weaken fun _ _ cleared => ⟨cleared, ?_⟩
  exact caller.afterFresh cleared.spares (by simpa using temporary)

/-- The place `self.f` in a destructor names the field `f` of `self`'s cell. -/
theorem selfField_located (prog : Program) (s : Name) (loc : Nat) (f : Name) (fuel : Nat) (m : Machine) :
    ReadOnly (placeRef prog fuel (selfEnv s loc) (.field (.var "self") f)) m ⟨loc, [.field f]⟩ := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    have self : (selfEnv s loc).lookup "self" = some ⟨⟨loc, []⟩, false, .struct s, false, some .deinit⟩ := rfl
    have step : fieldStep prog (selfEnv s loc) (.var "self") f = pure (.field f) := by
      by_cases len : (f == "_len") = true <;> simp [fieldStep, len, Interp.placeTy, self]
    simp only [placeRef]
    refine ReadOnly.nested 1 (ReadOnly.bind (a := .ref ⟨loc, [.field f]⟩) ?_ (ReadOnly.pure _ m))
    unfold placePart
    simp only [step]
    exact (variableResult self prog n m).bind (ReadOnly.pure _ m)

/-- Looking a field up in values that follow declared fields finds a value
for the type that the declaration finds. -/
theorem lookup_declared {W : Ty → Value → Prop} {f : Name} {u : Ty} : ∀ (fs : List (Name × Value))
    (ds : List (Name × Ty)), fs.map Prod.fst = ds.map Prod.fst → (∀ x d, (x, d) ∈ fs.zip ds → W d.2 x.2) →
    (ds.find? (·.1 == f)).map (·.2) = some u → ∃ w, fs.lookup f = some w ∧ W u w
  | _, [], _, _, found => by simp at found
  | [], _ :: _, names, _, _ => by simp at names
  | x :: fs, d :: ds, names, typed, found => by
    simp only [List.map_cons, List.cons.injEq] at names
    by_cases eq : d.1 = f
    · simp only [List.find?_cons, eq, beq_self_eq_true, Option.map_some, Option.some.injEq] at found
      exact ⟨x.2, by simp [List.lookup, names.1, eq], found ▸ typed x d (by simp)⟩
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr eq] at found
      obtain ⟨w, look, whole⟩ := lookup_declared fs ds names.2
        (fun y e mem => typed y e (List.mem_cons_of_mem _ mem)) found
      exact ⟨w, by simp [List.lookup, names.1, beq_eq_false_iff_ne.mpr (Ne.symm eq), look], whole⟩

/-- A field of a complete struct value is a complete value of its declared
type. -/
theorem Wholes.field {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s f : Name} {u : Ty}
    {sd : StructDecl} {v : Value} (found : Check.Declares prog s sd) (whole : W (.struct s) v)
    (declared : Check.declaredTy sd f = some u) : ∃ w, v.part [.field f] = some w ∧ W u w := by
  obtain ⟨fs, rfl⟩ := rel.struct whole
  obtain ⟨-, sd', found', names, typed⟩ := rel.fields whole
  cases found.unique found'
  obtain ⟨w, look, field⟩ := lookup_declared fs sd.fields names typed (Check.declaredTy_some.mp declared).1
  exact ⟨w, by simp [Value.part, look], field⟩

end MojoGrimoire.Soundness
