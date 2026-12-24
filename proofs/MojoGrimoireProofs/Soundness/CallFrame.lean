import MojoGrimoire.Check.Instantiate
import MojoGrimoireProofs.Soundness.InitializerGrammar
import MojoGrimoireProofs.Soundness.ReceiverShape
import MojoGrimoireProofs.Soundness.ListValue

/-!
What running code does to the cells it does not own. A function body
starts with its parameters, each bound to a part of a cell, so it may
change only those cells and the ones it allocates. The current call
grammar permits no writes to paths in struct cells. The frame of a body
lets two parameters overlap only when both are `read` parameters,
which the body never changes. A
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

/-- A parameter's value is no view of another value. -/
theorem ParamValue.noView {prog : Program} {t : Ty} {w : Value} (h : ParamValue prog t w) (u : Ty)
    (k : ViewAccess) : t ≠ .listIter u (.view k) := by
  rintro rfl
  rcases h with h | ⟨⟨_, eq⟩, -⟩
  · cases h with
    | scalar h => cases h
  · cases eq

/-- A parameter's value is no iterator over a list. -/
theorem ParamValue.noIter {prog : Program} {t : Ty} {w : Value} (h : ParamValue prog t w) (u : Ty)
    (k : ListTraversal) : t ≠ .listIter u k := by
  rintro rfl
  rcases h with h | ⟨⟨_, eq⟩, -⟩
  · cases h with
    | scalar h => cases h
  · cases eq

/-- A complete local can be borrowed as a parameter. -/
theorem LocalValue.param {t : Ty} {w : Value} (h : LocalValue t w) (prog : Program) :
    ParamValue prog t w := by
  cases h with
  | scalar typed => exact .inl (.scalar typed)
  | list elem counted typed => exact .inr ⟨⟨_, rfl⟩, .list elem counted typed⟩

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
  ∀ b ∈ named env, b.2.alias = false → b.2.owned = false →
    ∃ w, partAt store b.2.ref = some w ∧ ParamValue prog b.2.ty w

/-- What holds of an environment holds of each of its later parts. -/
theorem Borrowed.suffix {prog : Program} {new env : Env} {store : Array Value}
    (h : Borrowed prog (new ++ env) store) : Borrowed prog env store :=
  fun b mem => h b (by rw [named_append]; exact List.mem_append_right _ mem)

/-- At return, a borrowed scalar still has its type. A borrowed struct
can share its cell with other arguments. Its whole parts keep their
types, and a change to that cell requires a permitted path in one of
the caller's cells. -/
theorem ConfinedTo.overwrites_bound {fields : List Ref} {prog : Program} {env result outer : Env} {old new base : Array Value}
    (h : ConfinedTo fields env result old new) (borrowed : Borrowed prog env new)
    (grown : OverwritesAt fields outer base old)
    (bound : ∀ b ∈ named env, base.size ≤ b.2.ref.loc ∨ (b.2.owned = false ∧ b.2.ref.path = [] ∧
      (∃ c ∈ named outer, c.2.ref.loc = b.2.ref.loc) ∧ ∃ w, base[b.2.ref.loc]? = some w ∧ ScalarValue b.2.ty w) ∨
      StructRoot base b.2.ref)
    (plain : ∀ b ∈ named env, b.2.alias = false)
    (authorized : ∀ r ∈ fields, ∃ c ∈ named outer, c.2.ref.loc = r.loc) :
    OverwritesAt fields outer base new := by
  refine ⟨Nat.le_trans grown.size h.size, fun i lt => ?_⟩
  by_cases inside : ∃ b ∈ named env, b.2.ref.loc = i
  · obtain ⟨b, mem, rfl⟩ := inside
    rcases bound b mem with high | ⟨free, root, outerNamed, w, slot, typed⟩ | ⟨s, fs, slot⟩
    · omega
    · obtain ⟨w', now, typed'⟩ := borrowed b mem (plain b mem) free
      have now' : new[b.2.ref.loc]? = some w' := by simpa [partAt, root, Value.part] using now
      exact .inr ⟨outerNamed, .inl ⟨b.2.ty, w, w', slot, now', typed, typed'.toScalar typed.isScalar⟩⟩
    · have prior := grown.structChange slot
      obtain ⟨_, _, _, _, mid⟩ := prior.roots
      have updated := prior.trans (h.structs mid)
      by_cases borrows : ∃ c ∈ named outer, c.2.ref.loc = b.2.ref.loc
      · exact .inr ⟨borrows, .inr updated⟩
      · exact .inl (updated.unchanged fun r hr eq => borrows (eq ▸ authorized r hr))
  · have keep : new[i]? = old[i]? := h.outside i (Nat.lt_of_lt_of_le lt grown.size)
      fun b mem eq => inside ⟨b, mem, eq⟩
    rw [keep]
    exact grown.changes i lt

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

/-- The kinds of parameter that can borrow from a struct cell. A
read-only borrow names a struct. With mutable field arguments enabled
the borrow may instead name any whole part, including a scalar. -/
def StructBorrow (parts : Bool) (prm : Param) : Prop :=
  (prm.conv = .read ∧ ∃ S, prm.ty = .struct S) ∨ parts = true ∧ prm.conv = .mutable

/-- Each parameter has a binding of its name and type, owned exactly
for `var`. It denotes a complete value, either at a root or borrowed
from a struct cell. Lists always stay at roots. Parameters of different
names may overlap only when both are read-only. -/
structure ParamCellsAt (parts : Bool) (prog : Program) (params : List Param) (store : Array Value) (env : Env) : Prop where
  length : env.length = params.length
  cells : ∀ prm b, (prm, b) ∈ params.zip env → b.1 = prm.name ∧ ∃ r w,
    b.2 = ⟨r, prm.conv == .owned, prm.ty, false, prm.conv⟩ ∧ partAt store r = some w ∧ ParamValue prog prm.ty w ∧
      (r.path = [] ∨ StructBorrow parts prm ∧ (∀ u, prm.ty ≠ .list u) ∧ StructRoot store r)
  apart : ParamsApart params env

/-- Calls with mutable places restricted to scalar roots. -/
abbrev ParamCells := ParamCellsAt false

/-- No parameters are bound to no variables. -/
theorem ParamCells.nil (prog : Program) (store : Array Value) (parts : Bool := false) :
    ParamCellsAt parts prog [] store [] :=
  ⟨rfl, by simp, by simp [ParamsApart]⟩

/-- No variable that a call binds to a parameter is a reference bound with `ref`. -/
theorem ParamCellsAt.plain {parts} {prog : Program} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) : ∀ b ∈ env, b.2.alias = false := by
  intro b mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at hi ⊢; omega
  have pair := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at pair
  obtain ⟨-, r, w, binding, -⟩ := cells.cells _ _ pair
  rw [binding]

/-- No parameter of a call has the type `None`, so none is a mark. -/
theorem ParamCellsAt.named {parts} {prog : Program} {params : List Param} {store : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params store env) : named env = env := by
  refine named_eq fun b mem => isMark_ty fun none => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : i < (params.zip env).length := by simp [List.length_zip, cells.length] at hi ⊢; omega
  have pair := List.getElem_mem (l := params.zip env) lt
  simp only [List.getElem_zip] at pair
  obtain ⟨-, r, w, binding, -, value, -⟩ := cells.cells _ _ pair
  rw [binding] at none
  dsimp only at none
  rw [none] at value
  rcases value with value | ⟨⟨_, list⟩, -⟩
  · cases value with | scalar h => cases h
  · cases list

/-- The parameters keep their parts of cells in a store that keeps every
cell of the first. -/
theorem ParamCellsAt.grow {parts} {prog : Program} {params : List Param} {old new : Array Value} {env : Env}
    (cells : ParamCellsAt parts prog params old env) (kept : ∀ i < old.size, new[i]? = old[i]?) :
    ParamCellsAt parts prog params new env := by
  refine ⟨cells.length, fun prm b mem => ?_, cells.apart⟩
  obtain ⟨name, r, w, binding, part, whole, root⟩ := cells.cells prm b mem
  have same := kept r.loc (partAt_lt part)
  refine ⟨name, r, w, binding, by simpa only [partAt, same] using part, whole, ?_⟩
  rcases root with root | ⟨loan, ty, s, fs, slot⟩
  · exact .inl root
  · exact .inr ⟨loan, ty, s, fs, same.trans slot⟩

/-- A new parameter at a part of a cell that holds a complete value of its
type, and that overlaps another only when both are `read`, binds the
parameters. -/
theorem ParamCellsAt.cons {parts} {prog : Program} {prm : Param} {prms : List Param} {store : Array Value}
    {b : Name × Binding} {rest : Env} (cells : ParamCellsAt parts prog prms store rest) (name : b.1 = prm.name)
    (r : Ref) (w : Value) (binding : b.2 = ⟨r, prm.conv == .owned, prm.ty, false, prm.conv⟩)
    (part : partAt store r = some w) (whole : ParamValue prog prm.ty w)
    (root : r.path = [] ∨ StructBorrow parts prm ∧ (∀ u, prm.ty ≠ .list u) ∧ StructRoot store r)
    (away : ∀ q c, (q, c) ∈ prms.zip rest → Overlaps b.2.ref c.2.ref → prm.conv = .read ∧ q.conv = .read) :
    ParamCellsAt parts prog (prm :: prms) store (b :: rest) := by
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
      (("self", ⟨⟨loc, []⟩, false, .struct sd.name, false, some .out⟩) :: rest) (initReturns fd).body) m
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
  initializers : ∀ {sd : StructDecl} {fd : FunDecl}, Check.OrdinaryCallee sd.name → Check.Declares prog sd.name sd → sd.init = some fd →
    initializerEligible prog sd fd = true → SafeInitializerBody prog sd fd fuel

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeCalls.mono {prog : Program} {fuel k : Nat} (calls : SafeCalls prog fuel)
    (le : k ≤ fuel) : SafeCalls prog k where
  accepted := calls.accepted
  ordinary fd mem n lt := calls.ordinary fd mem n (Nat.lt_of_lt_of_le lt le)
  initializers callee found init eligible n lt := calls.initializers callee found init eligible n (Nat.lt_of_lt_of_le lt le)

end MojoGrimoire.Soundness
