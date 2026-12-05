import MojoGrimoire.Soundness.ScalarOperand

/-!
Scalar frames relate the checker's list of variables to the
interpreter's environment by name. Each variable has its own allocated
root cell: an owned local, or a parameter passed by value. The checker
lists a function's parameters in the reverse of the order in which the
interpreter binds them, so the relation is by name, not by position.
Distinct cells keep an update from changing any other variable,
including one that happens to hold a blank.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An owned scalar binding allocated at the root of a fresh store cell. -/
def scalarBinding (loc : Nat) (t : Ty) : Binding := ⟨⟨loc, []⟩, true, t, false⟩

/-- The binding of the scalar variable `v` at the root of the cell `loc`:
owned when the function owns `v`. -/
def varBinding (loc : Nat) (v : VarState) : Binding := ⟨⟨loc, []⟩, v.access == .owned, v.ty, false⟩

/-- An owned variable has an owned binding. -/
theorem varBinding_owned {loc : Nat} {v : VarState} (owned : v.access = .owned) :
    varBinding loc v = scalarBinding loc v.ty := by
  simp only [varBinding, scalarBinding, owned]
  rfl

/-- A scalar cell is blank or complete. Definite initialization and definite
emptiness each restrict the choice made by the current path. -/
structure ScalarCell (v : VarState) (w : Value) : Prop where
  access : ScalarAccess v.access
  scalar : v.ty = .int ∨ v.ty = .bool
  fits : w = .uninit ∨ ScalarValue v.ty w
  full : initialized v.uninit [] = true → ScalarValue v.ty w
  empty : initialized v.held [] = true → w = .uninit

/-- A variable that the environment finds is one of its bindings. -/
theorem lookup_mem {env : Env} {x : Name} {b : Binding} (found : env.lookup x = some b) :
    (x, b) ∈ env := by
  obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

/-- In an environment whose names are distinct, each binding is the one
its name finds. -/
theorem lookup_of_mem {env : Env} (distinct : (env.map Prod.fst).Nodup) {e : Name × Binding}
    (mem : e ∈ env) : env.lookup e.1 = some e.2 := by
  induction env with
  | nil => simp at mem
  | cons h t ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [List.lookup]
    · have ne : e.1 ≠ h.1 := fun eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih distinct.2 mem]

/-- A name that no binding of `new` has is found past them. -/
theorem lookup_append_out {new env : Env} {x : Name} (out : x ∉ new.map Prod.fst) :
    (new ++ env).lookup x = env.lookup x := by
  induction new with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at out
    simp [List.lookup, beq_eq_false_iff_ne.mpr out.1, ih out.2]

/-- Two bindings of different names in an environment whose cells are
pairwise apart are in different cells. -/
theorem apart_of_mem {env : Env} (apart : env.Pairwise (fun a b => a.2.ref.loc ≠ b.2.ref.loc))
    {a b : Name × Binding} (ha : a ∈ env) (hb : b ∈ env) (ne : a.1 ≠ b.1) :
    a.2.ref.loc ≠ b.2.ref.loc := by
  induction env with
  | nil => simp at ha
  | cons h t ih =>
    rw [List.pairwise_cons] at apart
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl ne
    · exact apart.1 b hb
    · exact Ne.symm (apart.1 a ha)
    · exact ih apart.2 ha hb

/-- The checker's variables `vars` and the environment `env` name the same
variables, each once, and each variable has a cell of its own, allocated
in the store and agreeing with the checker's state of the variable. -/
structure ScalarFrame (store : Array Value) (vars : List VarState) (env : Env) : Prop where
  names : (vars.map VarState.name).Perm (env.map Prod.fst)
  distinct : (vars.map VarState.name).Nodup
  cells : ∀ v ∈ vars, ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
    store[loc]? = some w ∧ ScalarCell v w
  apart : env.Pairwise (fun a b => a.2.ref.loc ≠ b.2.ref.loc)
  allocated : ∀ b ∈ env, b.2.ref.loc < store.size

namespace ScalarFrame

/-- No variables agree with no bindings. -/
theorem nil (store : Array Value) : ScalarFrame store [] [] :=
  ⟨.nil, .nil, by simp, .nil, by simp⟩

/-- The environment of a frame binds each name once. -/
theorem envDistinct {store vars env} (frame : ScalarFrame store vars env) :
    (env.map Prod.fst).Nodup :=
  frame.names.nodup_iff.mp frame.distinct

/-- Looking up any checker variable finds its own cell in the store. -/
theorem lookup {store vars env} (frame : ScalarFrame store vars env)
    {v : VarState} (mem : v ∈ vars) :
    ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
      store[loc]? = some w ∧ ScalarCell v w :=
  frame.cells v mem

end ScalarFrame

/-- Updating the store preserves the frame whenever its own cells are unchanged. -/
theorem ScalarFrame.keep {store other vars env} (frame : ScalarFrame store vars env)
    (same : ∀ b ∈ env, other[b.2.ref.loc]? = store[b.2.ref.loc]?) : ScalarFrame other vars env := by
  refine ⟨frame.names, frame.distinct, fun v mem => ?_, frame.apart, fun b mem => ?_⟩
  · obtain ⟨loc, w, name, slot, cell⟩ := frame.lookup mem
    exact ⟨loc, w, name, (same _ (lookup_mem name)).trans slot, cell⟩
  · have slot := (same b mem).trans (getElem?_pos store _ (frame.allocated b mem))
    exact (getElem?_eq_some_iff.mp slot).choose

/-- A store that keeps every cell of the frame's store keeps the frame. -/
theorem ScalarFrame.extend {store other vars env} (frame : ScalarFrame store vars env)
    (ext : Extends store other) : ScalarFrame other vars env :=
  frame.keep fun _ mem => ext.same _ (frame.allocated _ mem)

/-- The old addresses remain allocated and unchanged when a new local is allocated. -/
theorem ScalarFrame.push {store vars env} (frame : ScalarFrame store vars env) (w : Value) :
    ScalarFrame (store.push w) vars env := by
  apply frame.keep
  intro b mem
  simp [Array.getElem?_push, Nat.ne_of_lt (frame.allocated _ mem)]

/-- Allocating at the end of the store extends the matching frame. -/
theorem ScalarFrame.declare {store vars env v w} (frame : ScalarFrame store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ v.name) (cell : ScalarCell v w) :
    ScalarFrame (store.push w) (v :: vars) ((v.name, varBinding store.size v) :: env) := by
  have pushed := frame.push w
  refine ⟨?_, ?_, fun u mem => ?_, ?_, fun b mem => ?_⟩
  · simpa using frame.names.cons v.name
  · refine List.nodup_cons.mpr ⟨fun h => ?_, frame.distinct⟩
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp h
    exact fresh u mem eq
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, by simp [List.lookup], Array.getElem?_push_size, cell⟩
    · obtain ⟨loc, w', name, slot, old⟩ := pushed.lookup mem
      refine ⟨loc, w', ?_, slot, old⟩
      simp [List.lookup, beq_eq_false_iff_ne.mpr (fresh u mem), name]
  · refine List.pairwise_cons.mpr ⟨fun b mem => Ne.symm (Nat.ne_of_lt (frame.allocated b mem)), frame.apart⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · simp [varBinding]
    · exact Nat.lt_of_lt_of_le (frame.allocated b mem) (by simp)

/-- Leaving a nested scope keeps the outer variables, `vars.drop k`, which
name the variables of the outer environment `env`, in the cells they had. -/
theorem ScalarFrame.exit {store vars new env} {outer : List VarState}
    (frame : ScalarFrame store vars (new ++ env)) (k : Nat)
    (names : (vars.drop k).map VarState.name = outer.map VarState.name)
    (start : (outer.map VarState.name).Perm (env.map Prod.fst)) :
    ScalarFrame store (vars.drop k) env := by
  have split := frame.envDistinct
  rw [List.map_append, List.nodup_append] at split
  refine ⟨names ▸ start, ?_, fun v mem => ?_, ?_, fun b mem => ?_⟩
  · rw [List.map_drop]
    exact frame.distinct.sublist (List.drop_sublist _ _)
  · obtain ⟨loc, w, name, slot, cell⟩ := frame.lookup (List.mem_of_mem_drop mem)
    have inEnv : v.name ∈ env.map Prod.fst :=
      start.mem_iff.mp (names ▸ List.mem_map_of_mem mem)
    have out : v.name ∉ new.map Prod.fst := fun inNew => split.2.2 _ inNew _ inEnv rfl
    exact ⟨loc, w, (lookup_append_out out).symm.trans name, slot, cell⟩
  · exact frame.apart.sublist (List.sublist_append_right new env)
  · exact frame.allocated b (List.mem_append_right new mem)

/-- The expression `e` runs at every fuel at which every function is safe
to call with less fuel, from every store where the frame of `vars` and
`env` holds, and gives a value, an operand and a result of the type `t`. -/
def ScalarRuns (prog : Program) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ fuel m, SafeCalls prog fuel → ScalarFrame m.store vars env → ScalarEvaluation prog fuel env m e t

end MojoGrimoire.Soundness
