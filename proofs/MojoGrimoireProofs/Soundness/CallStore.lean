import MojoGrimoireProofs.Soundness.StructValue

/-!
A scalar overwrite keeps its type. In a struct cell the caller
specifies which paths may change. The empty list recovers the exact
frame of calls without mutable struct arguments. A confined run may
also clear or reassign a local, and add variables in fresh cells or
as aliases into cells of existing variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar has one type. -/
theorem ScalarValue.unique {t u : Ty} {w : Value} (ht : ScalarValue t w) (hu : ScalarValue u w) :
    t = u := by
  cases ht <;> cases hu <;> rfl

/-- Two references overlap when they are in the same cell and the path of
one is a prefix of the other's, so that a change through one may change
what the other reaches. -/
def Overlaps (a b : Ref) : Prop :=
  a.loc = b.loc ∧ (a.path <+: b.path ∨ b.path <+: a.path)

/-- The part of the store that the reference `r` names. -/
def partAt (store : Array Value) (r : Ref) : Option Value := store[r.loc]?.bind (·.get r.path)

/-- The part at the root of a cell is the cell's contents. -/
theorem partAt_root (store : Array Value) (loc : Nat) : partAt store ⟨loc, []⟩ = store[loc]? := by
  simp only [partAt]
  cases store[loc]? <;> rfl

/-- A part of the store is in one of its cells. -/
theorem partAt_lt {store : Array Value} {r : Ref} {w : Value} (part : partAt store r = some w) :
    r.loc < store.size := by
  simp only [partAt, Option.bind_eq_some_iff] at part
  obtain ⟨c, slot, -⟩ := part
  exact (getElem?_eq_some_iff.mp slot).choose

/-- An absent value has every part, each absent. -/
theorem Value.get_uninit : ∀ q : List Step, Value.uninit.get q = some .uninit
  | [] | .field _ :: _ | .elem _ :: _ | .listLength _ :: _ => rfl

/-- The part at a path that continues another is the part, at the rest of
the path, of the part the first leads to. -/
theorem Value.get_append : ∀ (v : Value) (p q : List Step), v.get (p ++ q) = (v.get p).bind (·.get q)
  | _, [], _ => rfl
  | v, .field f :: p, q => by
    cases v with
    | struct s fs =>
      cases h : fs.lookup f with
      | none => simp [Value.get, h]
      | some c => simp [Value.get, h, Value.get_append c p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | _ => rfl
  | v, .elem i :: p, q => by
    cases v with
    | list es =>
      cases h : es[i]? with
      | none => simp [Value.get, h]
      | some c => simp [Value.get, h, Value.get_append c p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | _ => rfl
  | v, .listLength t :: p, q => by
    cases v with
    | list es => simp [Value.get, Value.get_append _ p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | _ => rfl

/-- The reference `r` is in a cell that holds a struct. -/
def StructRoot (store : Array Value) (r : Ref) : Prop := ∃ s fs, store[r.loc]? = some (.struct s fs)

/-- A whole value of a struct type is a struct. -/
theorem WholeValue.structShape {prog : Program} {S : Name} {v : Value} (h : WholeValue prog (.struct S) v) :
    ∃ s fs, v = .struct s fs := by
  cases h with
  | scalar typed => cases typed
  | struct => exact ⟨_, _, rfl⟩

/-- A part at the root of a cell that holds a whole value of a struct
type is in a cell that holds a struct. -/
theorem StructRoot.ofRoot {prog : Program} {store : Array Value} {r : Ref} {S : Name} {w : Value}
    (root : r.path = []) (part : partAt store r = some w) (whole : WholeValue prog (.struct S) w) :
    StructRoot store r := by
  obtain ⟨s, fs, rfl⟩ := whole.structShape
  obtain ⟨loc, path⟩ := r
  subst root
  rw [partAt_root] at part
  exact ⟨s, fs, part⟩

/-- A struct cell may change only at the given references. Every whole
part keeps its type. For structs this uses the distinct field names of
an accepted program. The rest of the cell may be partly initialized. -/
structure StructChange (fields : List Ref) (i : Nat) (old new : Option Value) : Prop where
  roots : ∃ s fs gs, old = some (.struct s fs) ∧ new = some (.struct s gs)
  kept : ∀ path, (∀ r ∈ fields, ¬ Overlaps r ⟨i, path⟩) →
    new.bind (·.get path) = old.bind (·.get path)
  typed : ∀ path v, old.bind (·.get path) = some v →
    ∀ prog t, WholeValue prog t v → (∀ s, t = .struct s → checkProgram prog = .ok ()) →
    ∃ w, new.bind (·.get path) = some w ∧ WholeValue prog t w

namespace StructChange

variable {fields : List Ref} {i : Nat} {a b c : Option Value}

/-- Keeping a struct is a permissible update at any set of paths. -/
theorem same {s fs} (slot : a = some (.struct s fs)) (eq : b = a) : StructChange fields i a b :=
  ⟨⟨s, fs, fs, slot, eq.trans slot⟩, fun _ _ => by rw [eq],
    fun _ v get _ _ whole _ => ⟨v, by rw [eq, get], whole⟩⟩

/-- A cell disjoint from all permitted writes is unchanged. -/
theorem unchanged (h : StructChange fields i a b) (away : ∀ r ∈ fields, r.loc ≠ i) : b = a := by
  obtain ⟨s, fs, gs, old, new⟩ := h.roots
  rw [old, new]
  simpa only [old, new, Option.bind_some, Value.get] using h.kept [] (fun r mem overlap => away r mem overlap.1)

/-- Sequential writes preserve all the same typed and disjoint parts. -/
theorem trans (h : StructChange fields i a b) (next : StructChange fields i b c) :
    StructChange fields i a c := by
  obtain ⟨s, fs, gs, old, mid⟩ := h.roots
  obtain ⟨_, _, hs, mid', now⟩ := next.roots
  cases mid.symm.trans mid'
  refine ⟨⟨s, fs, hs, old, now⟩, fun p away => (next.kept p away).trans (h.kept p away), ?_⟩
  intro path v get prog t whole valid
  obtain ⟨w, part, typed⟩ := h.typed path v get prog t whole valid
  exact next.typed path w part prog t typed valid

end StructChange

/-- Old cells may change only if named. A scalar keeps its type, and
a struct changes only at the permitted paths. -/
structure OverwritesAt (fields : List Ref) (env : Env) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  changes : ∀ i < old.size, new[i]? = old[i]? ∨ (∃ b ∈ env, b.2.ref.loc = i) ∧
    ((∃ t w w', old[i]? = some w ∧ new[i]? = some w' ∧ ScalarValue t w ∧ ScalarValue t w') ∨
      StructChange fields i old[i]? new[i]?)

/-- Calls without mutable struct arguments permit only scalar changes. -/
abbrev Overwrites := OverwritesAt []

namespace OverwritesAt

variable {fields : List Ref} {env : Env} {old new : Array Value}

/-- A struct cell keeps its name, its whole parts and all disjoint parts. -/
theorem structChange (h : OverwritesAt fields env old new) {i : Nat} {s fs}
    (slot : old[i]? = some (.struct s fs)) : StructChange fields i old[i]? new[i]? := by
  rcases h.changes i (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨t, w, _, prev, _, typed, _⟩ | change⟩
  · exact .same slot same
  · cases prev.symm.trans slot
    cases typed
  · exact change

/-- A reference into a struct still starts in a struct cell. -/
theorem root (h : OverwritesAt fields env old new) {r : Ref} (atStruct : StructRoot old r) :
    StructRoot new r := by
  obtain ⟨_, _, slot⟩ := atStruct
  obtain ⟨s, _, fs, _, now⟩ := (h.structChange slot).roots
  exact ⟨s, fs, now⟩

/-- A whole part keeps its type. In the absence of writes to structs no
well-formedness of the program is needed. -/
theorem whole (h : OverwritesAt fields env old new) {r : Ref} {prog : Program} {t : Ty} {v : Value}
    (part : partAt old r = some v) (typed : WholeValue prog t v)
    (valid : ∀ s, t = .struct s → fields = [] ∨ checkProgram prog = .ok ()) :
    ∃ w, partAt new r = some w ∧ WholeValue prog t w := by
  obtain ⟨c, slot, get⟩ := Option.bind_eq_some_iff.mp part
  rcases h.changes r.loc (partAt_lt part) with same | ⟨_, ⟨u, _, w, prev, now, was, scalar⟩ | change⟩
  · exact ⟨v, by simpa only [partAt, same] using part, typed⟩
  · cases prev.symm.trans slot
    cases path : r.path with
    | nil =>
      rw [path] at get
      cases get
      cases typed with
      | scalar hv => exact ⟨w, by simp [partAt, now, path, Value.get], .scalar (ScalarValue.unique hv was ▸ scalar)⟩
      | struct => cases was
    | cons step rest =>
      rw [path] at get
      cases was <;> cases step <;> cases get
  · by_cases empty : fields = []
    · subst fields
      have kept := change.unchanged (by simp)
      exact ⟨v, by simpa only [partAt, kept] using part, typed⟩
    · exact change.typed _ _ part prog t typed fun s eq => (valid s eq).resolve_left empty

/-- A cell of the old store that holds a scalar holds a scalar of the same
type in the new one. -/
theorem scalar (h : OverwritesAt fields env old new) {i : Nat} {t : Ty}
    {w : Value} (slot : old[i]? = some w) (typed : ScalarValue t w) :
    ∃ w', new[i]? = some w' ∧ ScalarValue t w' := by
  rcases h.changes i (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨u, _, w', prev, now, hw, hw'⟩ | change⟩
  · exact ⟨w, same.trans slot, typed⟩
  · cases prev.symm.trans slot
    exact ⟨w', now, (ScalarValue.unique typed hw) ▸ hw'⟩
  · obtain ⟨_, _, _, prev, _⟩ := change.roots
    cases slot.symm.trans prev
    cases typed

/-- Sequential overwrites may change the same or different permitted parts. -/
theorem trans {a b c : Array Value} (first : OverwritesAt fields env a b)
    (second : OverwritesAt fields env b c) : OverwritesAt fields env a c := by
  refine ⟨Nat.le_trans first.size second.size, fun i lt => ?_⟩
  rcases first.changes i lt with same | ⟨named, ⟨t, w, _, prev, mid, hw, hw'⟩ | change⟩
  · rw [← same]
    exact second.changes i (Nat.lt_of_lt_of_le lt first.size)
  · obtain ⟨w'', now, hw''⟩ := second.scalar mid hw'
    exact .inr ⟨named, .inl ⟨t, w, w'', prev, now, hw, hw''⟩⟩
  · obtain ⟨_, _, _, _, mid⟩ := change.roots
    exact .inr ⟨named, .inr (change.trans (second.structChange mid))⟩

/-- An overwrite for some variables is one for any variables that include them. -/
theorem mono {env' : Env} (h : OverwritesAt fields env old new)
    (sub : ∀ b ∈ env, b ∈ env') : OverwritesAt fields env' old new := by
  refine ⟨h.size, fun i lt => ?_⟩
  exact (h.changes i lt).imp_right fun ⟨⟨b, mem, eq⟩, rest⟩ => ⟨⟨b, sub b mem, eq⟩, rest⟩

/-- Permitting a whole borrow includes all changes below it. This
also admits a scalar-only step among field writes. -/
theorem within {allowed : List Ref} (h : OverwritesAt fields env old new)
    (covers : ∀ r ∈ fields, ∃ a ∈ allowed, a.loc = r.loc ∧ a.path <+: r.path) :
    OverwritesAt allowed env old new := by
  refine ⟨h.size, fun i lt => ?_⟩
  rcases h.changes i lt with same | ⟨named, scalar | change⟩
  · exact .inl same
  · exact .inr ⟨named, .inl scalar⟩
  · refine .inr ⟨named, .inr ⟨change.roots, ?_, change.typed⟩⟩
    intro path away
    apply change.kept
    rintro r mem ⟨eq, overlap⟩
    obtain ⟨a, ha, same, up⟩ := covers r mem
    exact away a ha ⟨same.trans eq, overlap.elim (fun le => .inl (up.trans le))
      (List.prefix_or_prefix_of_prefix up)⟩

/-- A cell that no variable of the environment names keeps its contents. -/
theorem outside (h : OverwritesAt fields env old new) {i : Nat}
    (lt : i < old.size) (away : ∀ b ∈ env, b.2.ref.loc ≠ i) : new[i]? = old[i]? :=
  (h.changes i lt).resolve_right fun ⟨⟨b, mem, eq⟩, _⟩ => away b mem eq

/-- Overwrites do not change lists. -/
theorem list (h : OverwritesAt fields env old new) {i : Nat}
    {es : Storage Value} {cap : Nat} (slot : old[i]? = some (.list es cap)) : new[i]? = some (.list es cap) := by
  rcases h.changes i (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨_, _, _, prev, _, hw, _⟩ | change⟩
  · exact same.trans slot
  · cases prev.symm.trans slot
    cases hw
  · obtain ⟨_, _, _, prev, _⟩ := change.roots
    cases prev.symm.trans slot

end OverwritesAt

/-- A cell of `base` that holds a scalar in a store that overwrites `base`
held a scalar of the same type in `base`. -/
theorem OverwritesAt.back {fields} {env : Env} {base new : Array Value} (h : OverwritesAt fields env base new) {i : Nat}
    (lt : i < base.size) {t : Ty} {w : Value} (slot : new[i]? = some w) (typed : ScalarValue t w) :
    ∃ w0, base[i]? = some w0 ∧ ScalarValue t w0 := by
  rcases h.changes i lt with same | ⟨_, ⟨_, w0, _, old, now, h0, h'⟩ | change⟩
  · exact ⟨w, same ▸ slot, typed⟩
  · rw [slot] at now
    cases now
    exact ⟨w0, old, ScalarValue.unique h' typed ▸ h0⟩
  · obtain ⟨_, _, _, _, now⟩ := change.roots
    cases slot.symm.trans now
    cases typed

/-- A store that overwrites `base` keeps doing so once cells past `base`
change, as long as it keeps its size. -/
theorem OverwritesAt.past {fields} {env : Env} {base old new : Array Value} (h : OverwritesAt fields env base old)
    (size : new.size = old.size) (cells : List Nat) (high : ∀ l ∈ cells, base.size ≤ l)
    (kept : ∀ i, i ∉ cells → new[i]? = old[i]?) : OverwritesAt fields env base new := by
  refine ⟨size ▸ h.size, fun i lt => ?_⟩
  have out : i ∉ cells := fun mem => absurd (high i mem) (Nat.not_le.mpr lt)
  rw [kept i out]
  exact h.changes i lt

/-- A store overwrites itself under any permissions. -/
theorem OverwritesAt.refl {fields : List Ref} (env : Env) (store : Array Value) :
    OverwritesAt fields env store store :=
  ⟨Nat.le_refl _, fun _ _ => .inl rfl⟩

namespace Overwrites

/-- With no mutable struct paths, changed cells can only hold scalars. -/
theorem cells {env old new} (h : Overwrites env old new) (i : Nat) (lt : i < old.size) :
    new[i]? = old[i]? ∨ (∃ b ∈ env, b.2.ref.loc = i) ∧
      ∃ t w w', old[i]? = some w ∧ new[i]? = some w' ∧ ScalarValue t w ∧ ScalarValue t w' := by
  rcases h.changes i lt with same | ⟨named, scalar | change⟩
  · exact .inl same
  · exact .inr ⟨named, scalar⟩
  · exact .inl (change.unchanged (by simp))

/-- A store overwrites itself. -/
theorem refl (env : Env) (store : Array Value) : Overwrites env store store :=
  OverwritesAt.refl env store

/-- Allocating a new cell at the end of the store overwrites nothing. -/
theorem push (env : Env) (store : Array Value) (w : Value) : Overwrites env store (store.push w) :=
  ⟨by simp, fun i lt => .inl (by simp [Array.getElem?_push, Nat.ne_of_lt lt])⟩

end Overwrites

/-- A confined run changes only cells of its variables. Changes in a
struct cell are limited to the specified paths. New bindings are fresh
or share an old variable's cell. -/
structure ConfinedTo (fields : List Ref) (env result : Env) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  outside : ∀ i < old.size, (∀ b ∈ env, b.2.ref.loc ≠ i) → new[i]? = old[i]?
  structs : ∀ {i s fs}, old[i]? = some (.struct s fs) → StructChange fields i old[i]? new[i]?
  fresh : ∀ b ∈ result, b ∈ env ∨ old.size ≤ b.2.ref.loc ∨ ∃ c ∈ env, c.2.ref.loc = b.2.ref.loc

/-- A run with no mutable struct paths. -/
abbrev Confined := ConfinedTo []

namespace Confined

/-- Code that changes nothing is confined. -/
theorem refl (env : Env) (store : Array Value) : Confined env env store store :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun slot => .same slot rfl, fun _ mem => .inl mem⟩

/-- Code that overwrites only cells of its variables is confined to them. -/
theorem ofOverwrites {fields} {env : Env} {old new : Array Value} (h : OverwritesAt fields env old new) :
    ConfinedTo fields env env old new :=
  ⟨h.size, fun _ lt away => h.outside lt away, fun slot => h.structChange slot,
    fun _ mem => .inl mem⟩

end Confined

namespace ConfinedTo

variable {fields : List Ref}

/-- Two confined steps in a row are confined to the variables of the first. -/
theorem trans {env mid result : Env} {a b c : Array Value} (first : ConfinedTo fields env mid a b)
    (second : ConfinedTo fields mid result b c) : ConfinedTo fields env result a c := by
  refine ⟨Nat.le_trans first.size second.size, fun i lt away => ?_, fun {i s fs} slot => ?_,
    fun x mem => ?_⟩
  · have notMid : ∀ x ∈ mid, x.2.ref.loc ≠ i := by
      intro x mem
      rcases first.fresh x mem with old | high | ⟨c, inEnv, same⟩
      · exact away x old
      · omega
      · exact same ▸ away c inEnv
    rw [second.outside i (Nat.lt_of_lt_of_le lt first.size) notMid]
    exact first.outside i lt away
  · have kept := first.structs slot
    obtain ⟨_, _, _, _, mid⟩ := kept.roots
    exact kept.trans (second.structs mid)
  · rcases second.fresh x mem with old | high | ⟨c, inMid, same⟩
    · exact first.fresh x old
    · exact .inr (.inl (Nat.le_trans first.size high))
    · rcases first.fresh c inMid with old | high | ⟨d, inEnv, same'⟩
      · exact .inr (.inr ⟨c, old, same⟩)
      · exact .inr (.inl (same ▸ high))
      · exact .inr (.inr ⟨d, inEnv, same'.trans same⟩)

/-- Leaving a scope forgets the variables it added. -/
theorem scope {env result : Env} {old new : Array Value} (h : ConfinedTo fields env result old new) :
    ConfinedTo fields env env old new :=
  ⟨h.size, h.outside, h.structs, fun _ mem => .inl mem⟩

end ConfinedTo

namespace Confined

/-- Allocating a new variable at the end of the store is confined. -/
theorem push {env : Env} {b : Name × Binding} {store : Array Value} (w : Value)
    (loc : b.2.ref.loc = store.size) : Confined env (b :: env) store (store.push w) := by
  have h := Confined.ofOverwrites (Overwrites.push env store w)
  refine ⟨h.size, h.outside, h.structs, fun x mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inl (Nat.le_of_eq loc.symm))
  · exact .inl mem

/-- Adding a variable, such as a reference, in the cell of one of the
variables changes nothing and is confined. -/
theorem alias {env : Env} {b : Name × Binding} {store : Array Value}
    (shared : ∃ c ∈ env, c.2.ref.loc = b.2.ref.loc) : Confined env (b :: env) store store := by
  have h := Confined.refl env store
  refine ⟨h.size, h.outside, h.structs, fun x mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inr shared)
  · exact .inl mem

/-- Writing the cell of one of the variables, which holds no struct, is
confined. -/
theorem set {env : Env} {store : Array Value} {loc : Nat} (w : Value)
    (named : ∃ b ∈ env, b.2.ref.loc = loc) (notStruct : ∀ s fs, store[loc]? ≠ some (.struct s fs)) :
    Confined env env store (store.set! loc w) := by
  refine ⟨by simp, fun i _ away => ?_, fun {i s fs} slot => ?_, fun _ mem => .inl mem⟩
  · obtain ⟨b, mem, eq⟩ := named
    have ne : loc ≠ i := eq ▸ away b mem
    exact Array.getElem?_setIfInBounds_ne ne
  · have ne : loc ≠ i := fun eq => notStruct s fs (eq ▸ slot)
    exact .same slot (Array.getElem?_setIfInBounds_ne ne)

end Confined

end MojoGrimoire.Soundness
