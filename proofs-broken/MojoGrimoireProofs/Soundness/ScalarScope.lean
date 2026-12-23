import MojoGrimoireProofs.Soundness.ScalarPrint
import MojoGrimoireProofs.Soundness.ScalarWeaker

/-!
Scalar blocks grow their local environment at the front. Leaving a branch
or loop body discards exactly those new bindings. Outer cells still
reflect assignments performed inside the nested scope. A block changes no
cell that its starting variables do not name, and adds its locals in new
cells or, references bound with `ref`, in cells of its starting
variables, under the assumption that every function is safe to call with less
fuel. A `return` leaves the block early with a value of the body's result
type, after code that changed only the cells of its variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Execute one statement and the rest of its block at the next
smaller fuel. On either exit the same list of permitted paths applies
to the whole sequence. -/
theorem execBlock_cons {parts fields prog res before mid after stmt body env m}
    {midLive live : Bool} {n : Nat}
    (first : Executes (execStmt prog n false env stmt) m
      (fun result store => midLive = true ∧ ScopePostAt parts fields prog before mid env m.store result store)
      (ReturnPostAt fields prog res env m.store))
    (rest : ∀ inner (s : Machine), midLive = true → ScopePostAt parts fields prog before mid env m.store inner s.store →
      Executes (execBlock prog n false inner body) s
        (fun result store => live = true ∧ ScopePostAt parts fields prog mid after inner s.store result store)
        (ReturnPostAt fields prog res inner s.store)) :
    Executes (execBlock prog (n + 1) false env (stmt :: body)) m
      (fun result store => live = true ∧ ScopePostAt parts fields prog before after env m.store result store)
      (ReturnPostAt fields prog res env m.store) := by
  apply first.bind
  rintro inner state ⟨alive, done⟩
  exact (rest inner state alive done).mono
    (fun _ _ next => ⟨next.1, ScopePost.then_ done next.2⟩) fun _ _ ret => ReturnPost.after done ret

/-- A statement that finishes in a live state, followed by a block that
runs from it, executes in order. A statement that never finishes needs no
block after it. -/
theorem RunsBlock.cons {prog res before mid after stmt body} {midLive live : Bool}
    (first : RunsStmt prog res before mid midLive stmt)
    (rest : midLive = true → RunsBlock prog res mid after live body) :
    RunsBlock prog res before after live (stmt :: body) := by
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have calls := calls.mono (Nat.le_succ n)
    exact execBlock_cons (first n env m calls frame) fun inner state alive done =>
      rest alive n inner state calls done.frame

/-- Declaring a local extends the block's local scope by one fresh
binding, when its initializer, if any, runs and gives a value of its type. -/
theorem RunsStmt.declare {prog res vars x t init} (named : x ≠ "_") (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (value : ∀ e, init = some e → ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalExpr prog fuel env e) m
        (fun v store => LocalValue t v ∧ Overwrites env m.store store)) :
    RunsStmt prog res vars (scalarLocal x t init.isSome :: vars) true (.decl x t init) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execDecl named frame fresh ty (fun e eq n le => value e eq n env m (calls.mono le) frame) false).weaken
  rintro _ store ⟨⟨_, rfl⟩, next, confined⟩
  exact ScopePost.decl next confined

/-- Assigning a scalar, owned or a `mut` parameter, updates its checker binding and its cell,
leaving the names in scope unchanged. -/
theorem RunsStmt.assign {prog res vars e} {old new : VarState} (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty)
    (access : new.access = old.access) (writable : old.access = .owned ∨ old.access = .mutable)
    (typed : ScalarTyped prog vars e old.ty) (value : ValueTy old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) :
    RunsStmt prog res vars (setVar.go new vars) true (.assign (.var old.name) e) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execScalarAssign frame member name type access writable typed value newCell false calls).weaken
  rintro _ store ⟨rfl, after, confined⟩
  exact ScopePost.same after (setVar_names new vars) confined

/-- Printing values preserves the entire local scope. -/
theorem RunsStmt.print {prog res vars args}
    (typed : ∀ e ∈ args, (∃ t, ScalarTyped prog vars e t ∧ ValueTy t) ∨ ∃ text, e = .str text) :
    RunsStmt prog res vars vars true (.print args) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execScalarPrint frame args typed false calls).weaken
  rintro _ store ⟨rfl, after, confined⟩
  exact ScopePost.same after rfl confined

end MojoGrimoire.Soundness
