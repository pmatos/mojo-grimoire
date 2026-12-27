import MojoGrimoireProofs.Soundness.ScalarLocals
import MojoGrimoireProofs.Soundness.ScalarPrintOrder

/-!
A print of scalars and literal text either stops early, for lack of
fuel or stack or at an index out of bounds, or succeeds, in the order `printOrder` states: every argument is evaluated,
from left to right, before any is read. A successful print keeps the
local environment and overwrites the store for its variables: a call
among its arguments may add cells and overwrite the scalars of variables
passed `mut`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- An evaluated argument of `print` that loads still loads in a store
that overwrites its own. -/
theorem PartLoads.overwrite {env : Env} {store store' : Array Value} {part : Sum String Operand}
    (h : PartLoads store part) (more : Overwrites env store store') : PartLoads store' part := by
  match part, h with
  | .inl _, _ => trivial
  | .inr _, ⟨t, typed⟩ => exact ⟨t, typed.overwrite more⟩

/-- Evaluating arguments of `print` from left to right gives literal
text or operands that load in the store the last argument leaves. A
scalar argument may call a function and overwrite a variable. -/
theorem partsScalar {prog : Program} {vars : List VarState} {env : Env} {fuel : Nat}
    (calls : SafeCalls prog fuel) :
    ∀ (args : List Expr) (m : Machine), ScalarFrame prog m.store vars env →
      (∀ e ∈ args, (∃ t, ScalarTyped prog vars e t ∧ ValueTy t) ∨ ∃ text, e = .str text) →
      RunsAs (args.mapM (printPart (evalOperand prog fuel env))) m
        (fun os s => (∀ part ∈ os, PartLoads s.store part) ∧ Overwrites env m.store s.store)
  | [], _, _, _ => partsDone ⟨by simp, Overwrites.refl _ _⟩
  | e :: rest, m, frame, typed => by
    have first : RunsAs (printPart (evalOperand prog fuel env) e) m
        (fun part s => PartLoads s.store part ∧ Overwrites env m.store s.store) := by
      rcases typed e (.head _) with ⟨t, deriv, value⟩ | ⟨text, rfl⟩
      · have run := (evalScalarTyped deriv value fuel m calls frame).operand.runs
        rw [printPart_operand _ (a := e) (by intro _ eq; subst e; cases deriv)]
        exact run.bind fun _ _ ⟨loaded, more⟩ => RunsAs.pure ⟨⟨t, loaded⟩, more⟩
      · exact RunsAs.pure (a := Sum.inl text) ⟨trivial, Overwrites.refl _ _⟩
    apply partsOrder first
    rintro part s ⟨loads, grown⟩
    refine (partsScalar calls rest s (frame.overwrite grown) fun e mem => typed e (.tail _ mem)).weaken ?_
    rintro _ _ ⟨all, more⟩
    refine ⟨fun y mem => ?_, grown.trans more⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact loads.overwrite more
    · exact all y mem

/-- A scalar print statement keeps the local environment, and overwrites
the store for its variables by calling functions. -/
theorem execScalarPrint {prog vars env m fuel} (frame : ScalarFrame prog m.store vars env)
    (args : List Expr)
    (typed : ∀ e ∈ args, (∃ t, ScalarTyped prog vars e t ∧ ValueTy t) ∨ ∃ text, e = .str text)
    (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.print args)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store vars env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have bare : ∀ f rest, args ≠ .funRef f :: rest := fun f rest eq => by
      subst eq
      rcases typed _ (.head _) with ⟨_, deriv, _⟩ | ⟨_, eq⟩
      · cases deriv
      · cases eq
    exact RunsAs.executes (printOrder bare (partsScalar (calls.mono (Nat.le_succ n)) args m frame typed)
      (fun _ _ h => h.1)
      (fun _ _ ⟨_, grown⟩ _ _ _ _ _ => ⟨rfl, frame.overwrite (grown.pushed _), Confined.ofOverwrites (grown.pushed _)⟩))

end MojoGrimoire.Soundness
