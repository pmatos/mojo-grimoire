import MojoGrimoireProofs.Soundness.StructWrite

/-!
Turning one field assignment into a caller-visible effect. The store
contract quantifies over all typed observations of a part. This includes
a delayed scalar operand, a forwarded field, and a whole struct enclosing
the write. None needs the entire cell to be whole.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog other : Program} {t u : Ty} {v w : Value}

/-- Two whole values at the same type have the same shape. Every
typing of the first also holds of the second, even when the observation
uses another program's declarations. -/
theorem WholeValue.retype (before : WholeValue prog t v) (after : WholeValue prog t w)
    (observed : WholeValue other u v) : WholeValue other u w := by
  induction before using WholeValue.rec (motive_2 := fun ds fs _ =>
    ∀ {ds' gs}, WholeFields prog ds gs → WholeFields other ds' fs → WholeFields other ds' gs)
      generalizing u w with
  | scalar old =>
    cases observed with
    | scalar seen => cases ScalarValue.unique old seen; cases after with
      | scalar new => exact .scalar new
      | struct => cases old
    | struct => cases old
  | struct found fields ih =>
    cases after with
    | scalar sc => cases sc
    | struct found' next =>
      cases found.unique found'
      cases observed with
      | scalar sc => cases sc
      | struct decl seen => exact .struct decl (ih next seen)
  | nil =>
    rename_i after observed
    cases after
    cases observed
    exact .nil
  | cons _ _ ih tail =>
    rename_i after observed
    cases after with
    | cons new rest =>
      cases observed with
      | cons seen later => exact .cons (ih new seen) (tail rest later)

/-- Each field found in a whole struct has a declaration. -/
theorem WholeFields.declared {ds fs} {f : Name} (whole : WholeFields prog ds fs)
    (look : fs.lookup f = some v) :
    ∃ t, (ds.find? (·.1 == f)).map (·.2) = some t ∧ WholeValue prog t v := by
  induction whole using WholeFields.rec (motive_1 := fun _ _ _ => True) with
  | nil => cases look
  | @cons g _ _ _ _ x _ _ ih =>
    simp only [List.lookup, List.find?_cons] at look ⊢
    split at look
    · rename_i eq
      cases look
      exact ⟨_, by simp [eq_of_beq eq], x⟩
    · rename_i ne
      obtain ⟨t, decl, typed⟩ := ih look
      have diff : g ≠ f := fun eq => by simp [eq] at ne
      exact ⟨t, by simpa only [beq_false_of_ne diff, Bool.false_eq_true] using decl, typed⟩
  | _ => trivial

/-- The type of a whole value holds no pointer. -/
theorem WholeValue.bare (whole : WholeValue prog t v) : holdsPointer t = false := by
  cases whole with
  | scalar sc => cases sc <;> rfl
  | struct found => exact holdsPointer_struct found.2

/-- Every part reached within a whole value follows declared fields. -/
theorem WholeValue.reached {q : List Step} (whole : WholeValue prog t v) (read : v.part q = some w) :
    ∃ path : Path, q = path.map Step.field ∧ ∃ u, FieldPath prog t q u ∧ WholeValue prog u w := by
  induction q generalizing t v with
  | nil => cases read; exact ⟨[], rfl, t, .nil, whole⟩
  | cons step q ih =>
    cases whole with
    | scalar sc => cases sc <;> cases step <;> cases read
    | struct found fields =>
      cases step with
      | elem | listLength | bytes => cases read
      | field f =>
        obtain ⟨_, look, get⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨_, decl, child⟩ := fields.declared look
        obtain ⟨path, rfl, u, rest, typed⟩ := ih child get
        exact ⟨f :: path, rfl, u, .field found (declaredTy_some.mpr ⟨decl, child.bare⟩) rest, typed⟩

/-- A typed write preserves the type of every whole observation,
including those that contain it or lie within it. -/
theorem WholeValue.afterSet {cell next seen : Value} {p q : List Step}
    (old : WholeValue prog t v) (new : WholeValue prog t w) (only : FieldsOnly p)
    (read : cell.part p = some v) (set : cell.put p w = some next)
    (get : cell.part q = some seen) (typed : WholeValue other u seen)
    (valid : ∀ s, u = .struct s → checkProgram other = .ok ()) :
    ∃ result, next.part q = some result ∧ WholeValue other u result := by
  by_cases inside : p <+: q
  · obtain ⟨tail, rfl⟩ := inside
    rw [Value.part_append, read, Option.bind_some] at get
    obtain ⟨_, _, _, path, before⟩ := old.reached get
    obtain ⟨result, part, after⟩ := new.part path
    exact ⟨result, by rw [Value.part_append, get_set _ _ only set]; exact part, before.retype after typed⟩
  by_cases around : q <+: p
  · obtain ⟨tail, rfl⟩ := around
    rw [Value.part_append, get, Option.bind_some] at read
    obtain ⟨path, rfl, ty, declared, observed⟩ := typed.reached read
    cases typed with
    | scalar sc =>
      cases path with
      | nil => exact absurd (by simp : q ++ [].map Step.field <+: q) inside
      | cons => cases sc <;> cases read
    | struct found fields =>
      obtain ⟨result, changed, full⟩ := (WholeValue.struct found fields).setField
        (valid _ rfl) declared (old.retype new observed)
      rw [Value.put_append get changed] at set
      exact ⟨result, get_set _ _ (fun _ mem => only _ (List.mem_append_left _ mem)) set, full⟩
  exact ⟨seen, (get_set_apart w p q only ⟨inside, around⟩ set).trans get, typed⟩

/-- Replacing a whole part of a struct cell with another value of
the same type respects all observations of the caller. The part may
be the binding itself or a field below it. -/
theorem WholeValue.overwritePart {r : Ref} {prior : Array Value} {name fs next}
    {env : Env} {fields : List Ref} (full : WholeValue prog t v) (whole : WholeValue prog t w)
    (slot : prior[r.loc]? = some (.struct name fs)) (only : FieldsOnly r.path)
    (read : (Value.struct name fs).part r.path = some v)
    (update : (Value.struct name fs).put r.path w = some next)
    (inside : ∃ b ∈ named env, b.2.ref.loc = r.loc) (allowed : r ∈ fields) :
    OverwritesAt fields env prior (prior.set! r.loc next) := by
  refine ⟨by simp, fun i _ => ?_⟩
  by_cases same : r.loc = i
  · subst i
    have now : (prior.set! r.loc next)[r.loc]? = some next := by
      have lt : r.loc < prior.size := (getElem?_eq_some_iff.mp slot).choose
      simp [lt]
    refine .inr ⟨inside, .inr ⟨?_, ?_, ?_⟩⟩
    · rw [now]
      cases h : r.path with
      | nil =>
        rw [h] at read update
        cases read
        cases update
        cases full with
        | scalar sc => cases sc
        | struct =>
          cases whole with
          | scalar sc => cases sc
          | struct => exact ⟨name, fs, _, slot, rfl⟩
      | cons step rest =>
        rw [h] at only update
        obtain ⟨f, rfl⟩ := only step (.head _)
        simp only [Value.put, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at update
        obtain ⟨_, _, _, _, rfl⟩ := update
        exact ⟨name, fs, _, slot, rfl⟩
    · intro q away
      have paths : Diverge r.path q :=
        ⟨fun le => away r allowed ⟨rfl, .inl le⟩, fun le => away r allowed ⟨rfl, .inr le⟩⟩
      rw [now, show prior[r.loc]? = _ from slot]
      exact get_set_apart w _ _ only paths update
    · intro q part
      rw [now, show prior[r.loc]? = _ from slot]
      exact fun held _ _ typed valid => full.afterSet whole only read update held typed valid
  · exact .inl (Array.getElem?_setIfInBounds_ne same)

/-- A write through a named borrow, at a permitted absolute reference,
is an overwrite of the caller's store. This also covers a whole nested
struct replaced at once. -/
theorem FieldWrite.overwrites {base : Ref} {s : Name} {path : Path} {prior after : Array Value}
    {env : Env} {fields : List Ref} (effect : FieldWrite prog s base path w prior after)
    (root : StructRoot prior base) (held : partAt prior base = some v)
    (before : WholeValue prog (.struct s) v) (inside : ∃ b ∈ named env, b.2.ref = base)
    (allowed : ⟨base.loc, base.path ++ path.map Step.field⟩ ∈ fields) :
    OverwritesAt fields env prior after := by
  let r : Ref := ⟨base.loc, base.path ++ path.map Step.field⟩
  obtain ⟨t, declared, whole⟩ := effect.target
  obtain ⟨name, fs, slot⟩ := root
  obtain ⟨old, get, full⟩ := before.part declared
  have borrow : (Value.struct name fs).part base.path = some v := by
    simpa only [partAt, slot, Option.bind_some] using held
  have read : (Value.struct name fs).part r.path = some old := by
    simp [r, Value.part_append, borrow, get]
  have only : FieldsOnly r.path := effect.only.append (.map path)
  obtain ⟨next, update⟩ := set_of_get w r.path only read (by rintro rfl; cases full.initialized)
  have run := effect.run (freshMachine prior) rfl ⟨rfl, rfl, rfl⟩
  erw [writeRun (r := r) (m := (atStore prior)) slot update ⟨rfl, rfl, rfl⟩] at run
  cases run
  obtain ⟨b, mem, eq⟩ := inside
  exact full.overwritePart whole slot only read update ⟨b, mem, by rw [eq]⟩ allowed

end MojoGrimoire.Soundness
