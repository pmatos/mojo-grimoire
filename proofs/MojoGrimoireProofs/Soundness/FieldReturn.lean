import MojoGrimoireProofs.Soundness.FieldArguments

/-!
Restricting effects of a function to the arguments its caller passed
mutably. The bound environment contains full store paths, even when a
parameter names just a part of an enclosing borrow. The permission
seen by the caller is computed from its expressions and its own
environment, independently of the callee's parameter bindings.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Only mutable parameters grant permission to write through a binding. -/
def parameterWrites (params : List Param) (inner : Env) : List Ref :=
  (params.zip inner).filterMap fun (p, b) => if p.conv == .mutable then some b.2.ref else none

/-- The caller's exact destinations. A field chain starts at the part
bound to its variable. Copies and read-only borrows add no destination. -/
def fieldWrites (env : Env) (args : List Expr) (params : List Param) : List Ref :=
  (args.zip params).filterMap fun (a, p) => do
    guard (p.conv == .mutable)
    let .place q := a | none
    let (x, steps) ← fieldSteps q
    let b ← env.lookup x
    return ⟨b.ref.loc, b.ref.path ++ steps⟩

/-- The caller's cells containing the mutable arguments. The path
restriction on struct cells is additional to this cell restriction. -/
def writtenCells (env : Env) (writes : List Ref) : Env :=
  (named env).filter fun b => writes.any fun r => b.2.ref.loc == r.loc

/-- Each cell that a mutable argument may change belongs to a variable. -/
theorem named_written {env : Env} {writes : List Ref} : named (writtenCells env writes) = writtenCells env writes := by
  simp only [named, writtenCells, List.filter_filter]
  congr 1
  funext b
  cases isMark b <;> simp

variable {prog : Program} {vars : List VarState} {env inner : Env} {base store : Array Value}
  {args : List Expr} {params : List Param}

/-- A mutable binding denotes exactly the caller's path, starting
from a variable the caller has permission to change. -/
theorem FieldOrigin.writable {a p r} (origin : FieldOrigin prog vars env (a, p) r)
    (pair : (a, p) ∈ args.zip params) (writable : p.conv = .mutable) :
    r ∈ fieldWrites env args params ∧ ∃ c ∈ writtenCells env (fieldWrites env args params), c.2.ref.loc = r.loc := by
  cases origin with
  | @direct q prm v root steps path _ found access lookup bound mode borrow change =>
    have mem : (⟨root.loc, root.path ++ steps⟩ : Ref) ∈ fieldWrites env args params := by
      exact List.mem_filterMap.mpr ⟨_, pair, by simp [writable, path, lookup, partBinding, guard]⟩
    refine ⟨mem, _, List.mem_filter.mpr ⟨bound, List.any_eq_true.mpr ⟨_, mem, ?_⟩⟩, rfl⟩
    exact beq_self_eq_true _

/-- Every path that the body may change is a mutable argument in
the caller. In particular a fresh scalar copy cannot grant permission. -/
theorem FieldBindings.writable (bound : FieldBindings prog vars env base args params inner store)
    {r} (mem : r ∈ parameterWrites params inner) :
    r ∈ fieldWrites env args params ∧ ∃ c ∈ writtenCells env (fieldWrites env args params), c.2.ref.loc = r.loc := by
  obtain ⟨⟨p, b⟩, pair, atRef⟩ := List.mem_filterMap.mp mem
  by_cases writable : p.conv = .mutable <;> simp [writable] at atRef
  subst r
  rcases bound.sources p b pair with ⟨read, -⟩ | ⟨a, arg, origin, -⟩
  · rw [writable] at read
    cases read
  · exact origin.writable arg writable

end MojoGrimoire.Soundness
