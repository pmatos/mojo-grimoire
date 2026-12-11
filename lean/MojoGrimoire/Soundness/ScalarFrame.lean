import MojoGrimoire.Soundness.ScalarOperand
import MojoGrimoire.Soundness.ListValue
import MojoGrimoire.Soundness.StructValue
import MojoGrimoire.Soundness.RefScope

/-!
Scalar frames relate the checker's list of variables to the
interpreter's environment by name. Each variable that is no reference has
an allocated root cell: an owned local, a parameter passed by value, or a
`mut` parameter, in the caller's cell. The checker
lists a function's parameters in the reverse of the order in which the
interpreter binds them, so the relation is by name, not by position.
Two such variables overlap only when both are `read` parameters, which the
function never changes, so an update of a variable that may change
changes no other one, including one that happens to hold a blank.

A reference bound with `ref` has no cell of its own. The frame records
that its binding is not owned and writes through, that it lies at one of
its origins unless it may point into a temporary (`RefFrame`), and that its origins start from variables
declared before it (`PositionalRooted`), whether or not they hold a value
yet. It records no value for it: a read through it recovers the
initialization of its origins from the checker (`checkedAliasVar`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- An owned scalar binding allocated at the root of a fresh store cell. -/
def scalarBinding (loc : Nat) (t : Ty) : Binding := ⟨⟨loc, []⟩, true, t, false⟩

/-- The binding of the scalar variable `v` at the root of the cell `loc`:
owned when the function owns `v`. -/
def varBinding (loc : Nat) (v : VarState) : Binding := ⟨⟨loc, []⟩, v.access == .owned, v.ty, false⟩

/-- A scalar variable that the function does not own has a binding it
does not own. -/
theorem ScalarAccess.free {a : Access} (h : ScalarAccess a) (ne : a ≠ .owned) : (a == .owned) = false := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl ne
  · rfl
  · rfl

/-- An owned variable has an owned binding. -/
theorem varBinding_owned {loc : Nat} {v : VarState} (owned : v.access = .owned) :
    varBinding loc v = scalarBinding loc v.ty := by
  simp only [varBinding, scalarBinding, owned]
  rfl

/-- The cell of a variable of the fragment, a scalar or a list of
scalars, is blank or complete. Definite initialization and definite
emptiness each restrict the choice made by the current path. The cell of a
parameter that the function does not own, `read` or `mut`, always holds a
scalar. -/
structure ScalarCell (v : VarState) (w : Value) : Prop where
  access : ScalarAccess v.access
  ty : LocalTy v.ty
  fits : w = .uninit ∨ LocalValue v.ty w
  full : initialized v.uninit [] = true → LocalValue v.ty w
  empty : initialized v.held [] = true → w = .uninit
  borrowed : v.access ≠ .owned → ScalarValue v.ty w

/-- A value type of a local is a scalar. -/
theorem ValueTy.local {t : Ty} (value : ValueTy t) (ty : LocalTy t) : t = .int ∨ t = .bool := by
  rcases ty with h | ⟨u, rfl, -⟩
  · exact h
  · rcases value with h | h | h <;> cases h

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

/-- The cells of two variables of `vars` of different names that are no
references, as `env` binds them, overlap only when both are `read`
parameters, which the function never changes. -/
def CellsApart (vars : List VarState) (env : Env) : Prop :=
  ∀ v ∈ vars, ∀ w ∈ vars, v.name ≠ w.name → ∀ a b, env.lookup v.name = some a → env.lookup w.name = some b →
    a.alias = false → b.alias = false → Overlaps a.ref b.ref → v.access = .readOnly ∧ w.access = .readOnly

/-- A variable of the second of two aligned lists has one of the same
name, type and access in the first. -/
theorem Aligned.mem {vars other : List VarState} (same : Aligned vars other) {u : VarState} (mem : u ∈ other) :
    ∃ u' ∈ vars, u'.name = u.name ∧ u'.ty = u.ty ∧ u'.access = u.access := by
  have key : bindingKey u ∈ vars.map bindingKey := same ▸ List.mem_map_of_mem mem
  obtain ⟨u', hu', eq⟩ := List.mem_map.mp key
  simp only [bindingKey, Prod.mk.injEq] at eq
  exact ⟨u', hu', eq.1, eq.2.1, eq.2.2⟩

/-- Overlap depends only on the names and the access of the variables. -/
theorem CellsApart.aligned {vars other : List VarState} {env : Env} (apart : CellsApart vars env)
    (same : Aligned vars other) : CellsApart other env := by
  intro v hv w hw ne a b seenA seenB pa pb over
  obtain ⟨v', hv', nv, -, av⟩ := Aligned.mem same hv
  obtain ⟨w', hw', nw, -, aw⟩ := Aligned.mem same hw
  rw [← nv] at seenA ne
  rw [← nw] at seenB ne
  rw [← av, ← aw]
  exact apart v' hv' w' hw' ne a b seenA seenB pa pb over

/-- The binding of a reference bound with `ref`: the function does not own
it, and it writes through to its referent. -/
def RefBinding (v : VarState) (b : Binding) : Prop :=
  (∃ os m sub tmp, v.access = .alias os m sub tmp) ∧ b.owned = false ∧ b.alias = true

/-- The cell of a `read` parameter of a struct type: it holds a whole
value of the type, which the function never changes. -/
structure StructCell (prog : Program) (v : VarState) (w : Value) : Prop where
  access : v.access = .readOnly
  struct : ∃ S, v.ty = .struct S
  whole : WholeValue prog v.ty w

/-- The checker's variables `vars` and the environment `env` name the same
variables, each once. Each variable that is no reference has a cell,
allocated in the store and agreeing with the checker's state of the
variable: a local's cell, or a struct parameter's, which holds a whole
value of the program `prog`. Two such variables overlap only when both
are `read` parameters. Every other variable is a reference bound with
`ref`, bound, unless it may point into a temporary, to a reference at one
of its origins, which start from variables declared before it. -/
structure ScalarFrame (prog : Program) (store : Array Value) (vars : List VarState) (env : Env) : Prop where
  names : (vars.map VarState.name).Perm (env.map Prod.fst)
  distinct : (vars.map VarState.name).Nodup
  cells : ∀ v ∈ vars, ScalarAccess v.access → ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
    store[loc]? = some w ∧ (ScalarCell v w ∨ StructCell prog v w)
  refBindings : ∀ v ∈ vars, ¬ ScalarAccess v.access → ∃ b, env.lookup v.name = some b ∧ RefBinding v b
  apart : CellsApart vars env
  refs : RefFrame vars env
  positional : PositionalRooted vars
  allocated : ∀ b ∈ env, b.2.ref.loc < store.size
  noDeinit : NoDeinit prog

namespace ScalarFrame

/-- The environment of a frame binds each name once. -/
theorem envDistinct {prog store vars env} (frame : ScalarFrame prog store vars env) :
    (env.map Prod.fst).Nodup :=
  frame.names.nodup_iff.mp frame.distinct

/-- Two variables of a frame of different names, each bound at the root of
a cell and neither a reference, are in different cells when one of them
may change. -/
theorem apart_root {prog store vars env} (frame : ScalarFrame prog store vars env) {v w : VarState}
    (hv : v ∈ vars) (hw : w ∈ vars) (ne : v.name ≠ w.name) (writable : v.access ≠ .readOnly)
    {a b : Binding} (seenA : env.lookup v.name = some a) (seenB : env.lookup w.name = some b)
    (pa : a.alias = false) (pb : b.alias = false) (ra : a.ref.path = []) (rb : b.ref.path = []) :
    a.ref.loc ≠ b.ref.loc :=
  fun same => writable (frame.apart v hv w hw ne a b seenA seenB pa pb (Overlaps.root ra rb same)).1

/-- Looking up any checker variable that is no reference finds its
cell in the store. -/
theorem lookupAny {prog store vars env} (frame : ScalarFrame prog store vars env)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) :
    ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
      store[loc]? = some w ∧ (ScalarCell v w ∨ StructCell prog v w) :=
  frame.cells v mem access

/-- Looking up a checker variable of no struct type, and no reference,
finds its cell in the store, a local's cell. -/
theorem lookupLocal {prog store vars env} (frame : ScalarFrame prog store vars env)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) (ty : ∀ S, v.ty ≠ .struct S) :
    ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
      store[loc]? = some w ∧ ScalarCell v w := by
  obtain ⟨loc, w, name, slot, cell | cell⟩ := frame.cells v mem access
  · exact ⟨loc, w, name, slot, cell⟩
  · obtain ⟨S, hS⟩ := cell.struct
    exact absurd hS (ty S)

/-- Looking up a checker variable of a scalar type, and no reference,
finds its cell in the store, a local's cell. -/
theorem lookup {prog store vars env} (frame : ScalarFrame prog store vars env)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) (ty : v.ty = .int ∨ v.ty = .bool) :
    ∃ loc w, env.lookup v.name = some (varBinding loc v) ∧
      store[loc]? = some w ∧ ScalarCell v w :=
  frame.lookupLocal mem access fun S h => by rcases ty with t | t <;> rw [t] at h <;> cases h

/-- An initialized list variable, no reference, holds a list of complete
scalars at its root. -/
theorem lookupList {prog : Program} {vars : List VarState} {env : Env} {store : Array Value} {x : Name}
    {v : VarState} {u : Ty} (frame : ScalarFrame prog store vars env)
    (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) :
    ∃ loc es, env.lookup x = some (varBinding loc v) ∧ store[loc]? = some (.list es) ∧
      ∀ w ∈ es, ScalarValue u w := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ :=
    frame.lookupLocal (List.mem_of_find?_eq_some found) access (fun S h => by rw [list] at h; cases h)
  rw [name] at lookup
  have full := cell.full init
  rw [list] at full
  cases full with
  | scalar typed => cases typed
  | list _ typed => exact ⟨loc, _, lookup, slot, typed⟩

end ScalarFrame

/-- A cell that holds a scalar fits a variable whose cell it held one of
the same type. -/
theorem ScalarCell.overwrite {v : VarState} {t : Ty} {w w' : Value} (cell : ScalarCell v w)
    (old : ScalarValue t w) (new : ScalarValue t w') : ScalarCell v w' := by
  have ty : v.ty = t := by
    rcases cell.fits with rfl | typed
    · cases old
    · exact typed.scalarTy old
  have typed : ScalarValue v.ty w' := by rw [ty]; exact new
  refine ⟨cell.access, cell.ty, .inr (.scalar typed), fun _ => .scalar typed, fun held => ?_, fun _ => typed⟩
  have blank := cell.empty held
  subst blank
  cases old

/-- A store that overwrites the frame's store, with scalars of the same
types, keeps the frame. -/
theorem ScalarFrame.overwrite {prog store other vars env outer} (frame : ScalarFrame prog store vars env)
    (ext : Overwrites outer store other) : ScalarFrame prog other vars env := by
  refine ⟨frame.names, frame.distinct, fun v mem access => ?_, frame.refBindings, frame.apart, frame.refs,
    frame.positional, fun b mem => Nat.lt_of_lt_of_le (frame.allocated b mem) ext.size, frame.noDeinit⟩
  obtain ⟨loc, w, name, slot, cell⟩ := frame.lookupAny mem access
  rcases ext.cells loc (getElem?_eq_some_iff.mp slot).choose with same | ⟨-, t, w0, w', old, now, hw, hw'⟩
  · exact ⟨loc, w, name, same.trans slot, cell⟩
  · rw [slot] at old
    cases old
    rcases cell with cell | cell
    · exact ⟨loc, w', name, now, .inl (cell.overwrite hw hw')⟩
    · obtain ⟨S, hS⟩ := cell.struct
      have whole := cell.whole
      rw [hS] at whole
      cases whole with
      | scalar typed => cases typed
      | struct => cases hw

/-- The old addresses remain allocated and unchanged when a new local is allocated. -/
theorem ScalarFrame.push {prog store vars env} (frame : ScalarFrame prog store vars env) (w : Value) :
    ScalarFrame prog (store.push w) vars env :=
  frame.overwrite (Overwrites.push ([] : Env) store w)

/-- A name that a new binding does not have is looked up past it. -/
theorem lookup_cons_ne {env : Env} {x y : Name} {b : Binding} (ne : y ≠ x) :
    ((x, b) :: env).lookup y = env.lookup y := by
  simp [List.lookup, beq_eq_false_iff_ne.mpr ne]

/-- Allocating at the end of the store extends the matching frame. -/
theorem ScalarFrame.declare {prog store vars env v w} (frame : ScalarFrame prog store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ v.name) (cell : ScalarCell v w) :
    ScalarFrame prog (store.push w) (v :: vars) ((v.name, varBinding store.size v) :: env) := by
  have pushed := frame.push w
  have here : ((v.name, varBinding store.size v) :: env).lookup v.name = some (varBinding store.size v) := by
    simp [List.lookup]
  have past {u : VarState} (mem : u ∈ vars) :
      ((v.name, varBinding store.size v) :: env).lookup u.name = env.lookup u.name :=
    lookup_cons_ne (fresh u mem)
  have notRef : ¬ v.access matches .alias .. := by
    rcases cell.access with h | h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, fun u mem access => ?_, fun u mem access => ?_, ?_, ?_, ?_, fun b mem => ?_, frame.noDeinit⟩
  · simpa using frame.names.cons v.name
  · refine List.nodup_cons.mpr ⟨fun h => ?_, frame.distinct⟩
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp h
    exact fresh u mem eq
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, here, Array.getElem?_push_size, .inl cell⟩
    · obtain ⟨loc, w', name, slot, old⟩ := pushed.lookupAny mem access
      exact ⟨loc, w', (past mem).trans name, slot, old⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd cell.access access
    · obtain ⟨b, found, ref⟩ := frame.refBindings u mem access
      exact ⟨b, (past mem).trans found, ref⟩
  · have newer {u : VarState} (mem : u ∈ vars) {a : Binding} (seenA : env.lookup u.name = some a) :
        store.size ≠ a.ref.loc := fun eq => by
      have below : a.ref.loc < store.size := frame.allocated _ (lookup_mem seenA)
      omega
    intro u hu u' hu' ne a b seenA seenB pa pb over
    rcases List.mem_cons.mp hu with eu | old <;> rcases List.mem_cons.mp hu' with eu' | old'
    · exact absurd (by rw [eu, eu']) ne
    · subst eu
      rw [here] at seenA
      cases seenA
      exact absurd over.1 (newer old' ((past old').symm.trans seenB))
    · subst eu'
      rw [here] at seenB
      cases seenB
      exact absurd over.1.symm (newer old ((past old).symm.trans seenA))
    · rw [past old] at seenA
      rw [past old'] at seenB
      exact frame.apart u old u' old' ne a b seenA seenB pa pb over
  · refine frame.refs.push (List.find?_eq_none.mpr fun u mem eq => fresh u mem (eq_of_beq eq))
      (fun _ _ _ _ alias => absurd (by rw [alias]) notRef) (fun _ _ _ alias => absurd (by rw [alias]) notRef)
  · exact .cons (fun _ _ _ _ alias => absurd (by rw [alias]) notRef)
      (fun _ _ _ alias => absurd (by rw [alias]) notRef) (fun _ _ alias => absurd (by rw [alias]) notRef)
      frame.positional
  · rcases List.mem_cons.mp mem with rfl | mem
    · simp [varBinding]
    · exact Nat.lt_of_lt_of_le (frame.allocated b mem) (by simp)

/-- Leaving a nested scope keeps the outer variables, `vars.drop k`, which
name the variables of the outer environment `env`, in the cells they had,
and each reference among them that may not point into a temporary at one
of its origins. -/
theorem ScalarFrame.exit {prog store vars new env} {outer : List VarState}
    (frame : ScalarFrame prog store vars (new ++ env)) (k : Nat)
    (names : (vars.drop k).map VarState.name = outer.map VarState.name)
    (start : (outer.map VarState.name).Perm (env.map Prod.fst)) :
    ScalarFrame prog store (vars.drop k) env := by
  have split := frame.envDistinct
  rw [List.map_append, List.nodup_append] at split
  have keep {v : VarState} (mem : v ∈ vars.drop k) : (new ++ env).lookup v.name = env.lookup v.name := by
    have inEnv : v.name ∈ env.map Prod.fst :=
      start.mem_iff.mp (names ▸ List.mem_map_of_mem mem)
    exact lookup_append_out fun inNew => split.2.2 _ inNew _ inEnv rfl
  refine ⟨names ▸ start, ?_, fun v mem access => ?_, fun v mem access => ?_, ?_, ?_,
    frame.positional.drop k, fun b mem => ?_, frame.noDeinit⟩
  · rw [List.map_drop]
    exact frame.distinct.sublist (List.drop_sublist _ _)
  · obtain ⟨loc, w, name, slot, cell⟩ := frame.lookupAny (List.mem_of_mem_drop mem) access
    exact ⟨loc, w, (keep mem).symm.trans name, slot, cell⟩
  · obtain ⟨b, found, ref⟩ := frame.refBindings v (List.mem_of_mem_drop mem) access
    exact ⟨b, (keep mem).symm.trans found, ref⟩
  · intro v hv w hw ne a b seenA seenB
    rw [← keep hv] at seenA
    rw [← keep hw] at seenB
    exact frame.apart v (List.mem_of_mem_drop hv) w (List.mem_of_mem_drop hw) ne a b seenA seenB
  · exact RefFrame.exit_positional frame.refs frame.positional k frame.distinct frame.envDistinct
      (names ▸ start)
  · exact frame.allocated b (List.mem_append_right new mem)

/-- The expression `e` runs at every fuel at which every function is safe
to call with less fuel, from every store where the frame of `vars` and
`env` holds, and gives a value, an operand and a result of the type `t`. -/
def ScalarRuns (prog : Program) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ fuel m, SafeCalls prog fuel → ScalarFrame prog m.store vars env → ScalarEvaluation prog fuel env m e t

/-- The expression `e`, of a struct type `t`, runs at every fuel at which
every function is safe to call with less fuel, from every store where the
frame of `vars` and `env` holds, to a whole value of `t`, as a result and
as an operand, and overwrites only scalars in cells of the variables. -/
def StructRuns (prog : Program) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  ∀ fuel m, SafeCalls prog fuel → ScalarFrame prog m.store vars env →
    Executes (evalResult prog fuel env e) m
      (fun r s => (∃ v, r = .value v ∧ WholeValue prog t v) ∧ Overwrites env m.store s) ∧
    Executes (evalOperand prog fuel env e) m
      (fun o s => (∃ v, o = .val v ∧ WholeValue prog t v) ∧ Overwrites env m.store s)

/-- The expression `e` of the type `t` runs: as a scalar expression when
`t` is a value type, and as a construction when it is a struct type. -/
def TypedRuns (prog : Program) (vars : List VarState) (env : Env) (e : Expr) (t : Ty) : Prop :=
  (ValueTy t → ScalarRuns prog vars env e t) ∧ (∀ S, t = .struct S → StructRuns prog vars env e t)

end MojoGrimoire.Soundness
