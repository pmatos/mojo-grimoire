import MojoGrimoireProofs.Soundness.FrameCell

/-!
The relation between the checker's variables and the interpreter's
environment while a body of scalars, structs and lists runs
(`ScalarFrameAt`), and what looking a variable up in the environment gives.
`Soundness/ScalarFrame.lean` keeps the relation over writes, declarations
and the ends of scopes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.TypeCleanup

/-- The extra binding in an initializer expression is a receiver in
its own cell. Every initialized field has a whole value, even when the
whole receiver cannot yet be read. Ordinary frames instead have
references, for which the binding records no value. -/
abbrev ExtraBinding (building : Bool) (prog : Program) (store : Array Value)
    (v : VarState) (b : Binding) : Prop :=
  match building with
  | false => RefBinding v b
  | true => v.access = .constructing ∧ (b.alias = false ∧ b.ty = v.ty) ∧ b.ref.path = [] ∧
      ∃ w, store[b.ref.loc]? = some w ∧ (∀ t, ¬ ScalarValue t w) ∧
        ∀ {q : Path} {u : Ty}, FieldPath prog v.ty (q.map Step.field) u →
          initialized v.uninit q = true → ∃ part, w.part (q.map Step.field) = some part ∧ WholeValue prog u part

/-- A new variable hides no other, and no mark hides it. -/
theorem seen_cons {e : Name × Binding} {env : Env} (plain : isMark e = false)
    (seen : ∀ x b, (named env).lookup x = some b → env.lookup x = some b) :
    ∀ x b, (named (e :: env)).lookup x = some b → (e :: env).lookup x = some b := by
  intro x b at_
  rw [named_cons plain] at at_
  simp only [List.lookup] at at_ ⊢
  split at at_
  · exact at_
  · exact seen x b at_

/-- Leaving a scope hides no variable that was seen in it. -/
theorem seen_suffix {new env : Env} (distinct : ((named (new ++ env)).map Prod.fst).Nodup)
    (seen : ∀ x b, (named (new ++ env)).lookup x = some b → (new ++ env).lookup x = some b)
    {e : Name × Binding} (mem : e ∈ named env) :
    (new ++ env).lookup e.1 = some e.2 ∧ env.lookup e.1 = some e.2 := by
  have whole := seen _ _ (lookup_of_mem distinct (by rw [named_append]; exact List.mem_append_right _ mem))
  refine ⟨whole, ?_⟩
  rw [List.lookup_append] at whole
  cases inNew : new.lookup e.1 with
  | none => simpa [inNew] using whole
  | some b =>
    rw [inNew] at whole
    have same : (e.1, b) ∈ named new := by
      cases Option.some.inj whole
      exact mem_named (lookup_mem inNew) (by simpa using (List.mem_filter.mp mem).2)
    rw [named_append, List.map_append, List.nodup_append] at distinct
    exact absurd rfl (distinct.2.2 e.1 (List.mem_map.mpr ⟨_, same, rfl⟩) e.1 (List.mem_map_of_mem mem))

/-- The checker's variables `vars` and the environment `env` name the same
variables, each once, and no mark of a body hides one. A local is bound at a cell root and a borrowed part
of a struct cell at a whole value. Their contents agree with the
checker's state. Two direct bindings overlap only when both are `read`
parameters. Other bindings are references with earlier origins in
ordinary frames, or the separate receiver during construction. -/
structure ScalarFrameAt (parts : Bool) (prog : Program) (store : Array Value) (vars : List VarState) (env : Env)
    (building : Bool := false) : Prop where
  names : (vars.map VarState.name).Perm ((named env).map Prod.fst)
  distinct : (vars.map VarState.name).Nodup
  cells : ∀ v ∈ vars, ScalarAccess v.access → ∃ r w, (∃ conv, env.lookup v.name = some (partBinding r v conv)) ∧
    partAt store r = some w ∧ (r.path = [] ∧ ScalarCell v w ∨ BorrowCell parts prog v w ∧ StructRoot store r)
  refBindings : ∀ v ∈ vars, ¬ ScalarAccess v.access → ∃ b, env.lookup v.name = some b ∧ ExtraBinding building prog store v b
  apart : CellsApart vars env
  refs : RefFrame vars env
  positional : PositionalRooted vars
  allocated : ∀ b ∈ named env, b.2.ref.loc < store.size
  seen : ∀ x b, (named env).lookup x = some b → env.lookup x = some b
  noDeinit : NoDeinit prog
  structs : PlainStructs prog

/-- Existing scalar executions require direct scalar bindings at roots. -/
abbrev ScalarFrame (prog : Program) (store : Array Value) (vars : List VarState) (env : Env)
    (building : Bool := false) := ScalarFrameAt false prog store vars env building

namespace ScalarFrameAt

variable {building parts : Bool}

/-- The environment of a frame binds each name once. -/
theorem envDistinct {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building) :
    ((named env).map Prod.fst).Nodup :=
  frame.names.nodup_iff.mp frame.distinct

/-- Each binding that names a variable is the one that its name finds. -/
theorem found {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building)
    {e : Name × Binding} (mem : e ∈ named env) : env.lookup e.1 = some e.2 :=
  frame.seen _ _ (lookup_of_mem frame.envDistinct mem)

/-- The binding of a variable of a frame is no mark. -/
theorem bound {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building) {v : VarState}
    (mem : v ∈ vars) {b : Binding} (at_ : env.lookup v.name = some b) : (v.name, b) ∈ named env := by
  obtain ⟨e, inEnv, name⟩ := List.mem_map.mp (frame.names.mem_iff.mp (List.mem_map_of_mem mem))
  have other := frame.found inEnv
  rw [name, at_] at other
  obtain ⟨x, c⟩ := e
  cases Option.some.inj other
  exact name ▸ inEnv

/-- Two variables of a frame of different names, neither a reference, the
first bound at the root of a cell, are in different cells when the first
may change. -/
theorem apart_root {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building) {v w : VarState}
    (hv : v ∈ vars) (hw : w ∈ vars) (ne : v.name ≠ w.name) (writable : v.access ≠ .readOnly)
    {a b : Binding} (seenA : env.lookup v.name = some a) (seenB : env.lookup w.name = some b)
    (pa : a.alias = false) (pb : b.alias = false) (ra : a.ref.path = []) :
    a.ref.loc ≠ b.ref.loc :=
  fun same => writable (frame.apart v hv w hw ne a b seenA seenB pa pb
    ⟨same, .inl (by rw [ra]; exact List.nil_prefix)⟩).1

/-- Looking up any checker variable that is no reference finds the part
of a cell it is bound at in the store. -/
theorem lookupAny {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) :
    ∃ r w, (∃ conv, env.lookup v.name = some (partBinding r v conv)) ∧ partAt store r = some w ∧
      (r.path = [] ∧ ScalarCell v w ∨ BorrowCell parts prog v w ∧ StructRoot store r) :=
  frame.cells v mem access

/-- A scalar variable can be bound at a root or a borrowed part.
An initialized variable holds a scalar at that exact path. -/
theorem lookupScalar {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building)
    {x : Name} {v : VarState} (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (scalar : v.ty = .int ∨ v.ty = .bool) (init : initialized v.uninit [] = true) :
    ∃ r c w, (∃ conv, env.lookup x = some (partBinding r v conv)) ∧ store[r.loc]? = some c ∧
      c.part r.path = some w ∧ ScalarValue v.ty w := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨r, w, lookup, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) access
  obtain ⟨c, slot, read⟩ := Option.bind_eq_some_iff.mp held
  refine ⟨r, c, w, lookup.imp fun _ h => name ▸ h, slot, read, ?_⟩
  rcases cell with ⟨-, cell⟩ | ⟨cell, -⟩
  · exact (cell.full init).toScalar scalar
  · exact cell.whole.toScalar scalar

/-- A direct variable that cannot be a borrowed part names the
root of an allocated cell. -/
theorem lookupRoot {prog store vars env} (frame : ScalarFrameAt parts prog store vars env building)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access)
    (localOnly : ∀ w, ¬ BorrowCell parts prog v w) :
    ∃ loc w, (∃ conv, env.lookup v.name = some (varBinding loc v conv)) ∧
      store[loc]? = some w ∧ ScalarCell v w := by
  obtain ⟨⟨loc, path⟩, w, name, slot, ⟨root, cell⟩ | ⟨cell, -⟩⟩ := frame.lookupAny mem access
  · dsimp only at root
    subst root
    exact ⟨loc, w, name, by rwa [partAt_root] at slot, cell⟩
  · exact absurd cell (localOnly w)

end ScalarFrameAt

namespace ScalarFrame
variable {building : Bool}

/-- Without mutable field arguments every direct variable of
non-struct type lives at the root of a cell. -/
theorem lookupLocal {prog store vars env} (frame : ScalarFrame prog store vars env building)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) (ty : ∀ S, v.ty ≠ .struct S) :
    ∃ loc w, (∃ conv, env.lookup v.name = some (varBinding loc v conv)) ∧
      store[loc]? = some w ∧ ScalarCell v w := by
  refine frame.lookupRoot mem access ?_
  intro _ cell
  obtain ⟨_, S, hS⟩ | ⟨bad, _⟩ := cell.kind
  · exact absurd hS (ty S)
  · cases bad

/-- Looking up a checker variable of a scalar type, and no reference,
finds its cell in the store, a local's cell. -/
theorem lookup {prog store vars env} (frame : ScalarFrame prog store vars env building)
    {v : VarState} (mem : v ∈ vars) (access : ScalarAccess v.access) (ty : v.ty = .int ∨ v.ty = .bool) :
    ∃ loc w, (∃ conv, env.lookup v.name = some (varBinding loc v conv)) ∧
      store[loc]? = some w ∧ ScalarCell v w :=
  frame.lookupLocal mem access fun S h => by rcases ty with t | t <;> rw [t] at h <;> cases h

end ScalarFrame

end MojoGrimoire.Soundness
