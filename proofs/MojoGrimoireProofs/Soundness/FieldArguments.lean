import MojoGrimoireProofs.Soundness.FieldExclusive
import MojoGrimoireProofs.Soundness.StructArgument
import MojoGrimoireProofs.Soundness.ScalarOrder

/-!
Direct arguments drawn from struct parameters, including the parameter
itself and copied scalar fields. Use the same argument checking induction
as ordinary calls. A borrow and a scalar load may start at the very same
field. Only the borrow arrives as a place at binding time.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The parameter takes a struct or scalar by reference, or reads a
scalar by value. Register-passable structs by value are excluded. -/
def FieldParam (prog : Program) (prm : Param) : Prop :=
  (StructBorrow true prm ∧ passedByValue prog prm = false) ∨
    prm.conv = .read ∧ (prm.ty = .int ∨ prm.ty = .bool)

/-- Field parameters have one of the two borrowing conventions, even
when a scalar is copied for a read. -/
theorem FieldParam.mode {prog prm} (param : FieldParam prog prm) :
    prm.conv = .read ∨ prm.conv = .mutable := by
  rcases param with ⟨kind, _⟩ | ⟨read, _⟩
  · exact kind.imp And.left And.right
  · exact .inl read

/-- No direct field argument supplies an output parameter. -/
theorem FieldParam.noOut {prog prm} (param : FieldParam prog prm) : prm.conv ≠ .out := by
  rcases param.mode with h | h <;> simp [h]

/-- A declared chain of fields from a direct struct variable. The
chain may be empty. A borrowed scalar parameter can itself be
forwarded again, including one bound to a field. -/
inductive FieldSource (prog : Program) (vars : List VarState) : Expr → VarState → Ty → Prop where
  | place {p : Place} {v : VarState} {steps : List Step} {t : Ty}
      (path : fieldSteps p = some (v.name, steps))
      (found : vars.find? (·.name == v.name) = some v)
      (access : ScalarAccess v.access)
      (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool))
      (typed : pathTy prog v.ty p = some t) : FieldSource prog vars (.place p) v t

/-- Checking an argument supplies its parameter type and, for a mutable
borrow, permission to write through its root. -/
def CheckedFieldArg (prog : Program) (vars : List VarState) (a : Expr) (prm : Param) : Prop :=
  FieldParam prog prm ∧ ∃ v, FieldSource prog vars a v prm.ty ∧
    (prm.conv = .mutable → v.access.canChange = true)

variable {prog : Program} {s : Check.State} {env : Env} {m : Machine} {building : Bool}
    {a : Expr} {prm : Param}

/-- Each checked field produces a pending argument which loads to its
parameter type. Only a borrow contributes to the exclusivity premise. -/
structure PreparedField (prog : Program) (vars : List VarState) (env : Env)
    (store : Array Value) (a : Expr) (prm : Param) (p : Pending) : Prop where
  loads : PendingLoads store p
  typed : ArgAt prog env store prm (pendingValue store p) true
  copied : ∀ v, pendingValue store p = .value v → prm.conv = .read
  origin : ∀ r, pendingValue store p = .place r → FieldOrigin prog vars env (a, prm) r
  direct : ∀ rest, tempLocs (pendingValue store p :: rest) = tempLocs rest

/-- A direct argument starts from a complete borrowed part. The
part lies in a struct cell or is itself a scalar cell. -/
theorem fieldBase {vars} {v : VarState} {store}
    (frame : ScalarFrameAt true prog store vars env building)
    (found : vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
    (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool)) :
    ∃ base w, (∃ conv, env.lookup v.name = some (partBinding base v conv)) ∧ partAt store base = some w ∧
      v.access ≠ .owned ∧ WholeValue prog v.ty w ∧
      (StructRoot store base ∨ base.path = [] ∧ ScalarValue v.ty w) := by
  obtain ⟨base, w, lookup, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) access
  refine ⟨base, w, lookup, held, ?_⟩
  rcases cell with ⟨atRoot, scalar⟩ | ⟨cell, root⟩
  · rcases source with ⟨S, ty⟩ | ⟨borrowed, ty⟩
    · have localTy := scalar.ty
      rw [ty] at localTy
      rcases localTy with (h | h) | ⟨_, h, _⟩ <;> cases h
    have value := ((scalar.borrowed borrowed).param prog).toScalar ty
    exact ⟨borrowed, .scalar value, .inr ⟨atRoot, value⟩⟩
  · exact ⟨cell.free, cell.whole, .inl root⟩

/-- The bindings supplied to the body of a call. A fresh copy can
only be a read. Each borrow still has its exact source, type and
reference in the caller's store. -/
structure FieldBindings (prog : Program) (vars : List VarState) (env : Env) (base : Array Value)
    (args : List Expr) (params : List Param) (inner : Env) (store : Array Value) : Prop where
  cells : ParamCellsAt true prog params store inner
  grown : Overwrites [] base store
  sources : ∀ q b, (q, b) ∈ params.zip inner →
    (q.conv = .read ∧ base.size ≤ b.2.ref.loc) ∨
    (∃ a, (a, q) ∈ args.zip params ∧ FieldOrigin prog vars env (a, q) b.2.ref ∧
      ArgAt prog env base q (.place b.2.ref) true)

end MojoGrimoire.Soundness
