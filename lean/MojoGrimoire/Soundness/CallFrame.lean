import MojoGrimoire.Soundness.Execution
import MojoGrimoire.Soundness.ScalarOperators

/-!
What running code does to the cells it does not own. A function body
starts with its parameters, each bound to a cell of its own, so it may
change only those cells and the ones it allocates: its caller's cells
keep their contents across the call. A statement changes only the cells
of its own variables and the ones it allocates. Proofs about a body that
calls functions assume that every function is safe to call with less
fuel than the body has.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The store `new` keeps every cell of `old`, and may have more. -/
structure Extends (old new : Array Value) : Prop where
  size : old.size ≤ new.size
  same : ∀ i < old.size, new[i]? = old[i]?

namespace Extends

/-- A store extends itself. -/
theorem refl (store : Array Value) : Extends store store := ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- Extending an extension extends the first store. -/
theorem trans {a b c : Array Value} (first : Extends a b) (second : Extends b c) : Extends a c :=
  ⟨Nat.le_trans first.size second.size, fun i lt =>
    (second.same i (Nat.lt_of_lt_of_le lt first.size)).trans (first.same i lt)⟩

/-- A cell of the old store keeps its contents. -/
theorem get {old new : Array Value} (h : Extends old new) {i : Nat} {w : Value}
    (slot : old[i]? = some w) : new[i]? = some w :=
  (h.same i (getElem?_eq_some_iff.mp slot).choose).trans slot

end Extends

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

/-- Code that only extends the store is confined to any variables. -/
theorem ofExtends {env : Env} {old new : Array Value} (h : Extends old new) :
    Confined env env old new :=
  ⟨h.size, fun i lt _ => h.same i lt, fun _ mem => .inl mem⟩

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

/-- Code confined to variables in cells past those of `base`, run from a
store that extends `base`, leaves a store that extends `base`. -/
theorem extends_below {env result : Env} {old new base : Array Value}
    (h : Confined env result old new) (grown : Extends base old)
    (above : ∀ b ∈ env, base.size ≤ b.2.ref.loc) : Extends base new :=
  ⟨Nat.le_trans grown.size h.size, fun i lt =>
    (h.outside i (Nat.lt_of_lt_of_le lt grown.size) fun b mem eq =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (eq ▸ above b mem))).trans (grown.same i lt)⟩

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

/-- The variables `env` that a call binds to the parameters `params`, in
order: each parameter, under its name, at the root of a cell of its own
that holds a scalar of the parameter's type, owned when the parameter is
`var`. -/
structure ParamCells (params : List Param) (store : Array Value) (env : Env) : Prop where
  length : env.length = params.length
  cells : ∀ prm b, (prm, b) ∈ params.zip env → b.1 = prm.name ∧ ∃ loc w,
    b.2 = ⟨⟨loc, []⟩, prm.conv == .owned, prm.ty, false⟩ ∧ store[loc]? = some w ∧ ScalarValue prm.ty w
  apart : env.Pairwise (fun a b => a.2.ref.loc ≠ b.2.ref.loc)

/-- No parameters are bound to no variables. -/
theorem ParamCells.nil (store : Array Value) : ParamCells [] store [] := ⟨rfl, by simp, .nil⟩

/-- Every function of `prog` is safe to call at each fuel below `fuel`:
run from variables that bind its parameters to cells of their own, its
body gives back a value of its result type and changes no cell but
those of its parameters and the ones it allocates, or runs out of fuel or
stack. -/
def SafeCalls (prog : Program) (fuel : Nat) : Prop :=
  ∀ fd ∈ prog.funs, ∀ n < fuel, ∀ (m : Machine) (env : Env), ParamCells fd.params m.store env →
    Executes (runBody prog n fd.origin.isSome env fd.body) m
      (fun r store => Returns fd.result r ∧ Confined env env m.store store)

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeCalls.mono {prog : Program} {fuel k : Nat} (calls : SafeCalls prog fuel)
    (le : k ≤ fuel) : SafeCalls prog k :=
  fun fd mem n lt m => calls fd mem n (Nat.lt_of_lt_of_le lt le) m

end MojoGrimoire.Soundness
