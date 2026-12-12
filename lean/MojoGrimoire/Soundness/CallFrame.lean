import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Soundness.InitializerGrammar
import MojoGrimoire.Soundness.ReceiverShape
import MojoGrimoire.Soundness.ListValue

/-!
What running code does to the cells it does not own. A function body
starts with its parameters, each bound to a part of a cell, so it may
change only those cells and the ones it allocates, and no cell that holds
a struct: its caller's cells keep their contents across the call, but
those of the variables passed to its `mut` parameters, which hold scalars
of the same types. The frame of a body lets two parameters overlap only
when both are `read` parameters, which the body never changes. A
statement changes only the cells of its own variables and the ones it
allocates. A body can rely on ordinary functions and eligible initializers
being safe to call with less fuel. An explicit initializer additionally
receives a blank receiver in a separate cell and must complete it on
every successful exit.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The result `r` is a value of the type `t`: `None` for the type `None`,
or a scalar of a scalar type. -/
def Returns (t : Ty) (r : Result) : Prop :=
  ∃ v, r = .value v ∧ ValueOf t v

/-- A returned value stays one of its result type when its integer literals
narrow. -/
theorem Returns.narrow {t : Ty} {r : Result} (h : Returns t r) : Returns t r.narrow := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨v.narrow, rfl, hv.narrow⟩

/-- A complete parameter value. A list is typed by its declared element
type, even if it is empty. The types of struct fields stay unchanged. -/
def ParamValue (prog : Program) (t : Ty) (w : Value) : Prop :=
  WholeValue prog t w ∨ (∃ u, t = .list u) ∧ LocalValue t w

/-- A complete local can be borrowed as a parameter. -/
theorem LocalValue.param {t : Ty} {w : Value} (h : LocalValue t w) (prog : Program) :
    ParamValue prog t w := by
  cases h with
  | scalar typed => exact .inl (.scalar typed)
  | list elem typed => exact .inr ⟨⟨_, rfl⟩, .list elem typed⟩

/-- Outside list types, the original whole-value relation suffices. -/
theorem ParamValue.whole {prog : Program} {t : Ty} {w : Value} (h : ParamValue prog t w)
    (other : ∀ u, t ≠ .list u) : WholeValue prog t w :=
  h.resolve_right fun ⟨⟨u, eq⟩, _⟩ => other u eq

/-- A complete parameter at a scalar type holds a scalar. -/
theorem ParamValue.toScalar {prog : Program} {t : Ty} {w : Value} (h : ParamValue prog t w)
    (scalar : t = .int ∨ t = .bool) : ScalarValue t w :=
  h.elim (fun v => v.toScalar scalar) fun v => v.2.toScalar scalar

/-- Every variable of `env` that the code does not own, a `read` or a
`mut` parameter, holds a complete value of its type in `store`, at the part
of the cell it is bound to: a scalar, a list of scalars, or a struct of the program `prog`.
A reference bound with `ref` is left out: its referent may hold no value
yet. -/
def Borrowed (prog : Program) (env : Env) (store : Array Value) : Prop :=
  ∀ b ∈ env, b.2.alias = false → b.2.owned = false →
    ∃ w, partAt store b.2.ref = some w ∧ ParamValue prog b.2.ty w

/-- What holds of an environment holds of each of its later parts. -/
theorem Borrowed.suffix {prog : Program} {new env : Env} {store : Array Value}
    (h : Borrowed prog (new ++ env) store) : Borrowed prog env store :=
  fun b mem => h b (List.mem_append_right new mem)

/-- Code confined to variables that it does not own only in cells it was
given scalars in, at their roots, or that hold structs, and past those of
`base` otherwise, run from a store that overwrites `base`, leaves a store
that overwrites `base`: each such cell held a scalar of its variable's
type and holds another, or holds the struct it held. -/
theorem Confined.overwrites_bound {prog : Program} {env result outer : Env} {old new base : Array Value}
    (h : Confined env result old new) (borrowed : Borrowed prog env new) (grown : Overwrites outer base old)
    (bound : ∀ b ∈ env, base.size ≤ b.2.ref.loc ∨ (b.2.owned = false ∧ b.2.ref.path = [] ∧
      (∃ c ∈ outer, c.2.ref.loc = b.2.ref.loc) ∧ ∃ w, base[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
      StructRoot base b.2.ref)
    (plain : ∀ b ∈ env, b.2.alias = false) :
    Overwrites outer base new := by
  refine ⟨Nat.le_trans grown.size h.size, fun i lt => ?_⟩
  by_cases named : ∃ b ∈ env, b.2.ref.loc = i
  · obtain ⟨b, mem, rfl⟩ := named
    rcases bound b mem with high | ⟨free, root, outerNamed, w, slot, typed⟩ | ⟨s, fs, slot⟩
    · omega
    · obtain ⟨w', now, typed'⟩ := borrowed b mem (plain b mem) free
      have now' : new[b.2.ref.loc]? = some w' := by simpa [partAt, root, Value.get] using now
      exact .inr ⟨outerNamed, b.2.ty, w, w', slot, now', typed, typed'.toScalar typed.isScalar⟩
    · have kept := grown.keepsStruct lt slot
      exact .inl ((h.structs _ (Nat.lt_of_lt_of_le lt grown.size) s fs (kept.trans slot)).trans kept)
  · have keep : new[i]? = old[i]? := h.outside i (Nat.lt_of_lt_of_le lt grown.size)
      fun b mem eq => named ⟨b, mem, eq⟩
    rcases grown.cells i lt with same | ⟨outerNamed, t, w, w', o, n, hw, hw'⟩
    · exact .inl (keep.trans same)
    · exact .inr ⟨outerNamed, t, w, w', o, keep.trans n, hw, hw'⟩

/-- The cells of two of the variables `env` that bind the parameters
`params`, of different names, overlap only when both parameters are `read`
parameters. -/
def ParamsApart (params : List Param) (env : Env) : Prop :=
  ∀ prm b, (prm, b) ∈ params.zip env → ∀ prm' b', (prm', b') ∈ params.zip env → b.1 ≠ b'.1 →
    Overlaps b.2.ref b'.2.ref → prm.conv = .read ∧ prm'.conv = .read

/-- A new parameter that overlaps another only when both are `read` keeps
the parameters apart. -/
theorem ParamsApart.consRead {params : List Param} {env : Env} (apart : ParamsApart params env)
    (prm : Param) {b : Name × Binding}
    (away : ∀ q c, (q, c) ∈ params.zip env → Overlaps b.2.ref c.2.ref → prm.conv = .read ∧ q.conv = .read) :
    ParamsApart (prm :: params) (b :: env) := by
  intro q c hc q' c' hc' ne over
  simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hc hc'
  rcases hc with ⟨rfl, rfl⟩ | hc <;> rcases hc' with ⟨rfl, rfl⟩ | hc'
  · exact absurd rfl ne
  · exact away q' c' hc' over
  · exact (away q c hc ⟨over.1.symm, over.2.symm⟩).symm
  · exact apart q c hc q' c' hc' ne over

/-- The variables `env` that a call binds to the parameters `params`, in
order: each parameter, under its name, at a part of a cell that holds a
complete value of the parameter's type, owned when the parameter is `var`.
The part is the root of the cell, unless the parameter has a struct type
and the cell holds a struct. A `mut` parameter's cell is the caller's,
and so may be a `read` struct or list parameter's. The cells of two parameters of
different names overlap only when both are `read` parameters. -/
structure ParamCells (prog : Program) (params : List Param) (store : Array Value) (env : Env) : Prop where
  length : env.length = params.length
  cells : ∀ prm b, (prm, b) ∈ params.zip env → b.1 = prm.name ∧ ∃ r w,
    b.2 = ⟨r, prm.conv == .owned, prm.ty, false⟩ ∧ partAt store r = some w ∧ ParamValue prog prm.ty w ∧
      (r.path = [] ∨ (∃ S, prm.ty = .struct S) ∧ StructRoot store r)
  apart : ParamsApart params env

/-- No parameters are bound to no variables. -/
theorem ParamCells.nil (prog : Program) (store : Array Value) : ParamCells prog [] store [] :=
  ⟨rfl, by simp, by simp [ParamsApart]⟩

/-- No variable that a call binds to a parameter is a reference bound with `ref`. -/
theorem ParamCells.plain {prog : Program} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCells prog params store env) : ∀ b ∈ env, b.2.alias = false := by
  intro b mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at hi ⊢; omega
  have pair := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at pair
  obtain ⟨-, r, w, binding, -⟩ := cells.cells _ _ pair
  rw [binding]

/-- The parameters keep their parts of cells in a store that keeps every
cell of the first. -/
theorem ParamCells.grow {prog : Program} {params : List Param} {old new : Array Value} {env : Env}
    (cells : ParamCells prog params old env) (kept : ∀ i < old.size, new[i]? = old[i]?) :
    ParamCells prog params new env := by
  refine ⟨cells.length, fun prm b mem => ?_, cells.apart⟩
  obtain ⟨name, r, w, binding, part, whole, root⟩ := cells.cells prm b mem
  have same := kept r.loc (partAt_lt part)
  refine ⟨name, r, w, binding, by simpa only [partAt, same] using part, whole, ?_⟩
  rcases root with root | ⟨ty, s, fs, slot⟩
  · exact .inl root
  · exact .inr ⟨ty, s, fs, same.trans slot⟩

/-- A new parameter at a part of a cell that holds a complete value of its
type, and that overlaps another only when both are `read`, binds the
parameters. -/
theorem ParamCells.cons {prog : Program} {prm : Param} {prms : List Param} {store : Array Value}
    {b : Name × Binding} {rest : Env} (cells : ParamCells prog prms store rest) (name : b.1 = prm.name)
    (r : Ref) (w : Value) (binding : b.2 = ⟨r, prm.conv == .owned, prm.ty, false⟩)
    (part : partAt store r = some w) (whole : ParamValue prog prm.ty w)
    (root : r.path = [] ∨ (∃ S, prm.ty = .struct S) ∧ StructRoot store r)
    (away : ∀ q c, (q, c) ∈ prms.zip rest → Overlaps b.2.ref c.2.ref → prm.conv = .read ∧ q.conv = .read) :
    ParamCells prog (prm :: prms) store (b :: rest) := by
  refine ⟨by simp [cells.length], fun q c mem => ?_, cells.apart.consRead prm away⟩
  simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | mem
  · exact ⟨name, r, w, binding, part, whole, root⟩
  · exact cells.cells q c mem

/-- Safety of a single initializer body at each smaller fuel. The ordinary
parameters are bound to complete values apart from the blank receiver. On
return there are no pending paths. Apart from completing that receiver,
the body may allocate cells, change its scalar parameters and clear owned
ones. Each borrowed parameter still holds a complete value. -/
def SafeInitializerBody (prog : Program) (sd : StructDecl) (fd : FunDecl) (fuel : Nat) : Prop :=
  ∀ n < fuel, ∀ (m : Machine) (rest : Env) (loc : Nat) (blank : Value),
    ParamCells prog fd.params.tail m.store rest →
    (∀ b ∈ rest, b.2.ref.loc ≠ loc) →
    m.store[loc]? = some blank →
    ReceiverPathReady prog (.struct sd.name) [[]] blank →
    blank.empty = !sd.fields.isEmpty →
    Executes (runBody prog n fd.origin.isSome
      (("self", ⟨⟨loc, []⟩, false, .struct sd.name, false⟩) :: rest) (initReturns fd).body) m
      (fun _ store => ∃ v, ReceiverPathReady prog (.struct sd.name) [] v ∧
        Confined rest rest (m.store.setIfInBounds loc v) store ∧ Borrowed prog rest store)

/-- An accepted program supplies two call contracts at smaller fuel.
Ordinary functions return a value of their result type and preserve
borrowed arguments. Eligible initializers complete a fresh receiver. -/
structure SafeCalls (prog : Program) (fuel : Nat) : Prop where
  accepted : checkProgram prog = .ok ()
  ordinary : ∀ fd ∈ prog.funs, ∀ n < fuel, ∀ (m : Machine) (env : Env), ParamCells prog fd.params m.store env →
    Executes (runBody prog n fd.origin.isSome env fd.body) m
      (fun r store => Returns fd.result r ∧ Confined env env m.store store ∧ Borrowed prog env store)
  initializers : ∀ {sd : StructDecl} {fd : FunDecl}, findStruct prog sd.name = some sd → sd.init = some fd →
    initializerEligible prog sd fd = true → SafeInitializerBody prog sd fd fuel

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeCalls.mono {prog : Program} {fuel k : Nat} (calls : SafeCalls prog fuel)
    (le : k ≤ fuel) : SafeCalls prog k where
  accepted := calls.accepted
  ordinary fd mem n lt := calls.ordinary fd mem n (Nat.lt_of_lt_of_le lt le)
  initializers found init eligible n lt := calls.initializers found init eligible n (Nat.lt_of_lt_of_le lt le)

end MojoGrimoire.Soundness
