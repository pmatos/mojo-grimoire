import MojoGrimoire.Soundness.StructValue

/-!
What running code does to the cells it does not own. A function body
starts with its parameters, each bound to a cell of its own, so it may
change only those cells and the ones it allocates: its caller's cells
keep their contents across the call, but those of the variables passed
to its `mut` parameters, which hold scalars of the same types. A statement changes only the cells
of its own variables and the ones it allocates. Proofs about a body that
calls functions assume that every function is safe to call with less
fuel than the body has.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar has one type. -/
theorem ScalarValue.unique {t u : Ty} {w : Value} (ht : ScalarValue t w) (hu : ScalarValue u w) :
    t = u := by
  cases ht <;> cases hu <;> rfl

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

end Overwrites

/-- Running code from the variables `env` to the variables `result` changed
no cell of `old` that `env` does not name, and each variable it added is
in a cell that `old` did not have. -/
structure Confined (env result : Env) (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  outside : ∀ i < old.size, (∀ b ∈ env, b.2.ref.loc ≠ i) → new[i]? = old[i]?
  fresh : ∀ b ∈ result, b ∈ env ∨ old.size ≤ b.2.ref.loc

namespace Confined

/-- Code that changes nothing is confined. -/
theorem refl (env : Env) (store : Array Value) : Confined env env store store :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ mem => .inl mem⟩

/-- Code that overwrites only cells of its variables is confined to them. -/
theorem ofOverwrites {env : Env} {old new : Array Value} (h : Overwrites env old new) :
    Confined env env old new :=
  ⟨h.size, fun _ lt away => h.outside lt away, fun _ mem => .inl mem⟩

/-- Two confined steps in a row are confined to the variables of the first. -/
theorem trans {env mid result : Env} {a b c : Array Value} (first : Confined env mid a b)
    (second : Confined mid result b c) : Confined env result a c := by
  refine ⟨Nat.le_trans first.size second.size, fun i lt away => ?_, fun x mem => ?_⟩
  · have notMid : ∀ x ∈ mid, x.2.ref.loc ≠ i := by
      intro x mem
      rcases first.fresh x mem with old | high
      · exact away x old
      · omega
    rw [second.outside i (Nat.lt_of_lt_of_le lt first.size) notMid]
    exact first.outside i lt away
  · rcases second.fresh x mem with old | high
    · exact first.fresh x old
    · exact .inr (Nat.le_trans first.size high)

/-- Leaving a scope forgets the variables it added. -/
theorem scope {env result : Env} {old new : Array Value} (h : Confined env result old new) :
    Confined env env old new :=
  ⟨h.size, h.outside, fun _ mem => .inl mem⟩

/-- Allocating a new variable at the end of the store is confined. -/
theorem push {env : Env} {b : Name × Binding} {store : Array Value} (w : Value)
    (loc : b.2.ref.loc = store.size) : Confined env (b :: env) store (store.push w) := by
  refine ⟨by simp, fun i lt _ => ?_, fun x mem => ?_⟩
  · simp [Array.getElem?_push, Nat.ne_of_lt lt]
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr (Nat.le_of_eq loc.symm)
    · exact .inl mem

/-- Writing the cell of one of the variables is confined. -/
theorem set {env : Env} {store : Array Value} {loc : Nat} (w : Value)
    (named : ∃ b ∈ env, b.2.ref.loc = loc) : Confined env env store (store.set! loc w) := by
  refine ⟨by simp, fun i _ away => ?_, fun _ mem => .inl mem⟩
  obtain ⟨b, mem, eq⟩ := named
  have ne : loc ≠ i := eq ▸ away b mem
  exact Array.getElem?_setIfInBounds_ne ne

end Confined

/-- The result `r` is a value of the type `t`: `None` for the type `None`,
or a scalar of a scalar type. -/
def Returns (t : Ty) (r : Result) : Prop :=
  ∃ v, r = .value v ∧ ValueOf t v

/-- A returned value stays one of its result type when its integer literals
narrow. -/
theorem Returns.narrow {t : Ty} {r : Result} (h : Returns t r) : Returns t r.narrow := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨v.narrow, rfl, hv.narrow⟩

/-- Every variable of `env` that the code does not own, a `read` or a
`mut` parameter, holds a whole value of its type in `store`: a scalar, or
a struct of the program `prog`. -/
def Borrowed (prog : Program) (env : Env) (store : Array Value) : Prop :=
  ∀ b ∈ env, b.2.owned = false → ∃ w, store[b.2.ref.loc]? = some w ∧ WholeValue prog b.2.ty w

/-- What holds of an environment holds of each of its later parts. -/
theorem Borrowed.suffix {prog : Program} {new env : Env} {store : Array Value}
    (h : Borrowed prog (new ++ env) store) : Borrowed prog env store :=
  fun b mem => h b (List.mem_append_right new mem)

/-- Code confined to variables that it does not own only in cells it
was given scalars in, and past those of `base` otherwise, run from a store
that overwrites `base`, leaves a store that overwrites `base`: each such
cell held a scalar of its variable's type and holds another. -/
theorem Confined.overwrites_bound {prog : Program} {env result outer : Env} {old new base : Array Value}
    (h : Confined env result old new) (borrowed : Borrowed prog env new) (grown : Overwrites outer base old)
    (bound : ∀ b ∈ env, base.size ≤ b.2.ref.loc ∨ (b.2.owned = false ∧
      (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧ ∃ w, base[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w)) :
    Overwrites outer base new := by
  refine ⟨Nat.le_trans grown.size h.size, fun i lt => ?_⟩
  by_cases named : ∃ b ∈ env, b.2.ref.loc = i
  · obtain ⟨b, mem, rfl⟩ := named
    rcases bound b mem with high | ⟨free, outerNamed, w, slot, typed⟩
    · omega
    · obtain ⟨w', now, typed'⟩ := borrowed b mem free
      exact .inr ⟨outerNamed, b.2.ty, w, w', slot, now, typed, typed'.toScalar typed.isScalar⟩
  · have keep : new[i]? = old[i]? := h.outside i (Nat.lt_of_lt_of_le lt grown.size)
      fun b mem eq => named ⟨b, mem, eq⟩
    rcases grown.cells i lt with same | ⟨outerNamed, t, w, w', o, n, hw, hw'⟩
    · exact .inl (keep.trans same)
    · exact .inr ⟨outerNamed, t, w, w', o, keep.trans n, hw, hw'⟩

/-- The variables `env` that a call binds to the parameters `params`, in
order: each parameter, under its name, at the root of a cell of its own
that holds a whole value of the parameter's type, owned when the
parameter is `var`. A `mut` parameter's cell is the caller's. -/
structure ParamCells (prog : Program) (params : List Param) (store : Array Value) (env : Env) : Prop where
  length : env.length = params.length
  cells : ∀ prm b, (prm, b) ∈ params.zip env → b.1 = prm.name ∧ ∃ loc w,
    b.2 = ⟨⟨loc, []⟩, prm.conv == .owned, prm.ty, false⟩ ∧ store[loc]? = some w ∧ WholeValue prog prm.ty w
  apart : env.Pairwise (fun a b => a.2.ref.loc ≠ b.2.ref.loc)

/-- No parameters are bound to no variables. -/
theorem ParamCells.nil (prog : Program) (store : Array Value) : ParamCells prog [] store [] := ⟨rfl, by simp, .nil⟩

/-- Every function of `prog` is safe to call at each fuel below `fuel`:
run from variables that bind its parameters to cells of their own, its
body gives back a value of its result type, changes no cell but those of
its parameters and the ones it allocates, and leaves a whole value of its type
in the cell of each parameter it does not own, `read` or `mut`, or runs
out of fuel or stack, or stops at an index out of bounds. -/
def SafeCalls (prog : Program) (fuel : Nat) : Prop :=
  ∀ fd ∈ prog.funs, ∀ n < fuel, ∀ (m : Machine) (env : Env), ParamCells prog fd.params m.store env →
    Executes (runBody prog n fd.origin.isSome env fd.body) m
      (fun r store => Returns fd.result r ∧ Confined env env m.store store ∧ Borrowed prog env store)

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeCalls.mono {prog : Program} {fuel k : Nat} (calls : SafeCalls prog fuel)
    (le : k ≤ fuel) : SafeCalls prog k :=
  fun fd mem n lt m => calls fd mem n (Nat.lt_of_lt_of_le lt le) m

end MojoGrimoire.Soundness
