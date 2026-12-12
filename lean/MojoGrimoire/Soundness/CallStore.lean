import MojoGrimoire.Soundness.StructValue

/-!
The store that running code leaves, as its caller sees it. One store
overwrites another for some variables when every cell keeps its contents
but a scalar of one of those variables, which may come to hold another
scalar of the same type. A run is confined to its variables when it
changes no other cell of the store it starts from, and no cell that holds
a struct, and every variable it adds lives in a new cell or in the cell
of one of its variables. A reference names a part of a cell, and two
references overlap when one leads to a part of what the other reaches.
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
  | [] => rfl
  | .field _ :: _ => rfl
  | .elem _ :: _ => rfl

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
    | int _ | intLit _ | bool _ | none | fn _ | list _ => rfl
  | v, .elem i :: p, q => by
    cases v with
    | list es =>
      cases h : es[i]? with
      | none => simp [Value.get, h]
      | some c => simp [Value.get, h, Value.get_append c p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | int _ | intLit _ | bool _ | none | fn _ | struct _ _ => rfl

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

/-- The store `new` keeps every cell of `old`, and may have more, except
that a cell of one of the variables `env` that holds a scalar may come to
hold another scalar of the same type. -/
structure Overwrites (env : Env) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  cells : ∀ i < old.size, new[i]? = old[i]? ∨ (∃ b ∈ env, b.2.ref.loc = i) ∧
    ∃ t w w', old[i]? = some w ∧ new[i]? = some w' ∧ ScalarValue t w ∧ ScalarValue t w'

namespace Overwrites

/-- A store overwrites itself. -/
theorem refl (env : Env) (store : Array Value) : Overwrites env store store :=
  ⟨Nat.le_refl _, fun _ _ => .inl rfl⟩

/-- A cell of the old store that holds a scalar holds a scalar of the same
type in the new one. -/
theorem scalar {env : Env} {old new : Array Value} (h : Overwrites env old new) {i : Nat} {t : Ty}
    {w : Value} (slot : old[i]? = some w) (typed : ScalarValue t w) :
    ∃ w', new[i]? = some w' ∧ ScalarValue t w' := by
  rcases h.cells i (getElem?_eq_some_iff.mp slot).choose with same | ⟨-, u, w0, w', old, now, hw, hw'⟩
  · exact ⟨w, same.trans slot, typed⟩
  · rw [slot] at old
    cases old
    exact ⟨w', now, (ScalarValue.unique typed hw) ▸ hw'⟩

/-- Overwriting an overwrite of the first store overwrites it. -/
theorem trans {env : Env} {a b c : Array Value} (first : Overwrites env a b)
    (second : Overwrites env b c) : Overwrites env a c := by
  refine ⟨Nat.le_trans first.size second.size, fun i lt => ?_⟩
  have ltb := Nat.lt_of_lt_of_le lt first.size
  rcases first.cells i lt with same | ⟨named, t, w, w', old, mid, hw, hw'⟩
  · rcases second.cells i ltb with same' | ⟨named, t, w, w', old, now, hw, hw'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨named, t, w, w', same ▸ old, now, hw, hw'⟩
  · obtain ⟨w'', now, hw''⟩ := second.scalar mid hw'
    exact .inr ⟨named, t, w, w'', old, now, hw, hw''⟩

/-- An overwrite for some variables is one for any variables that include them. -/
theorem mono {env env' : Env} {old new : Array Value} (h : Overwrites env old new)
    (sub : ∀ b ∈ env, b ∈ env') : Overwrites env' old new := by
  refine ⟨h.size, fun i lt => ?_⟩
  rcases h.cells i lt with same | ⟨⟨b, mem, eq⟩, rest⟩
  · exact .inl same
  · exact .inr ⟨⟨b, sub b mem, eq⟩, rest⟩

/-- Allocating a new cell at the end of the store overwrites nothing. -/
theorem push (env : Env) (store : Array Value) (w : Value) : Overwrites env store (store.push w) :=
  ⟨by simp, fun i lt => .inl (by simp [Array.getElem?_push, Nat.ne_of_lt lt])⟩

/-- A cell of the old store that no variable of `env` names keeps its contents. -/
theorem outside {env : Env} {old new : Array Value} (h : Overwrites env old new) {i : Nat}
    (lt : i < old.size) (away : ∀ b ∈ env, b.2.ref.loc ≠ i) : new[i]? = old[i]? := by
  rcases h.cells i lt with same | ⟨⟨b, mem, eq⟩, -⟩
  · exact same
  · exact (away b mem eq).elim

/-- A cell that holds a struct holds no scalar, so it keeps its contents. -/
theorem keepsStruct {env : Env} {old new : Array Value} (h : Overwrites env old new) {i : Nat}
    (lt : i < old.size) {s : Name} {fs : List (Name × Value)} (slot : old[i]? = some (.struct s fs)) :
    new[i]? = old[i]? := by
  rcases h.cells i lt with same | ⟨-, t, w, -, o, -, hw, -⟩
  · exact same
  · rw [slot] at o
    cases o
    cases hw

/-- A cell that holds a list holds it in every store that overwrites the
first: only scalars are overwritten. -/
theorem list {env : Env} {old new : Array Value} (h : Overwrites env old new) {i : Nat}
    {es : List Value} (slot : old[i]? = some (.list es)) : new[i]? = some (.list es) := by
  rcases h.cells i (getElem?_eq_some_iff.mp slot).choose with same | ⟨-, t, w, w', old, -, hw, -⟩
  · exact same.trans slot
  · rw [slot] at old
    cases old
    cases hw

end Overwrites

/-- Running code from the variables `env` to the variables `result` changed
no cell of `old` that `env` does not name, nor one that holds a struct,
and each variable it added is in a cell that `old` did not have or in the
cell of one of `env`, as a reference bound with `ref` is. -/
structure Confined (env result : Env) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  outside : ∀ i < old.size, (∀ b ∈ env, b.2.ref.loc ≠ i) → new[i]? = old[i]?
  structs : ∀ i < old.size, ∀ s fs, old[i]? = some (.struct s fs) → new[i]? = old[i]?
  fresh : ∀ b ∈ result, b ∈ env ∨ old.size ≤ b.2.ref.loc ∨ ∃ c ∈ env, c.2.ref.loc = b.2.ref.loc

namespace Confined

/-- Code that changes nothing is confined. -/
theorem refl (env : Env) (store : Array Value) : Confined env env store store :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ mem => .inl mem⟩

/-- Code that overwrites only cells of its variables is confined to them. -/
theorem ofOverwrites {env : Env} {old new : Array Value} (h : Overwrites env old new) :
    Confined env env old new :=
  ⟨h.size, fun _ lt away => h.outside lt away, fun _ lt _ _ slot => h.keepsStruct lt slot,
    fun _ mem => .inl mem⟩

/-- Two confined steps in a row are confined to the variables of the first. -/
theorem trans {env mid result : Env} {a b c : Array Value} (first : Confined env mid a b)
    (second : Confined mid result b c) : Confined env result a c := by
  refine ⟨Nat.le_trans first.size second.size, fun i lt away => ?_, fun i lt s fs slot => ?_,
    fun x mem => ?_⟩
  · have notMid : ∀ x ∈ mid, x.2.ref.loc ≠ i := by
      intro x mem
      rcases first.fresh x mem with old | high | ⟨c, inEnv, same⟩
      · exact away x old
      · omega
      · exact same ▸ away c inEnv
    rw [second.outside i (Nat.lt_of_lt_of_le lt first.size) notMid]
    exact first.outside i lt away
  · have kept := first.structs i lt s fs slot
    rw [second.structs i (Nat.lt_of_lt_of_le lt first.size) s fs (kept.trans slot), kept]
  · rcases second.fresh x mem with old | high | ⟨c, inMid, same⟩
    · exact first.fresh x old
    · exact .inr (.inl (Nat.le_trans first.size high))
    · rcases first.fresh c inMid with old | high | ⟨d, inEnv, same'⟩
      · exact .inr (.inr ⟨c, old, same⟩)
      · exact .inr (.inl (same ▸ high))
      · exact .inr (.inr ⟨d, inEnv, same'.trans same⟩)

/-- Leaving a scope forgets the variables it added. -/
theorem scope {env result : Env} {old new : Array Value} (h : Confined env result old new) :
    Confined env env old new :=
  ⟨h.size, h.outside, h.structs, fun _ mem => .inl mem⟩

/-- Allocating a new variable at the end of the store is confined. -/
theorem push {env : Env} {b : Name × Binding} {store : Array Value} (w : Value)
    (loc : b.2.ref.loc = store.size) : Confined env (b :: env) store (store.push w) := by
  refine ⟨by simp, fun i lt _ => ?_, fun i lt _ _ _ => ?_, fun x mem => ?_⟩
  · simp [Array.getElem?_push, Nat.ne_of_lt lt]
  · simp [Array.getElem?_push, Nat.ne_of_lt lt]
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr (.inl (Nat.le_of_eq loc.symm))
    · exact .inl mem

/-- Adding a variable, such as a reference, in the cell of one of the
variables changes nothing and is confined. -/
theorem alias {env : Env} {b : Name × Binding} {store : Array Value}
    (shared : ∃ c ∈ env, c.2.ref.loc = b.2.ref.loc) : Confined env (b :: env) store store := by
  refine ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun x mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inr shared)
  · exact .inl mem

/-- Writing the cell of one of the variables, which holds no struct, is
confined. -/
theorem set {env : Env} {store : Array Value} {loc : Nat} (w : Value)
    (named : ∃ b ∈ env, b.2.ref.loc = loc) (notStruct : ∀ s fs, store[loc]? ≠ some (.struct s fs)) :
    Confined env env store (store.set! loc w) := by
  refine ⟨by simp, fun i _ away => ?_, fun i _ s fs slot => ?_, fun _ mem => .inl mem⟩
  · obtain ⟨b, mem, eq⟩ := named
    have ne : loc ≠ i := eq ▸ away b mem
    exact Array.getElem?_setIfInBounds_ne ne
  · have ne : loc ≠ i := fun eq => notStruct s fs (eq ▸ slot)
    exact Array.getElem?_setIfInBounds_ne ne

end Confined

end MojoGrimoire.Soundness
