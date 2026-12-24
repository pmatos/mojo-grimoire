import MojoGrimoireProofs.Soundness.InitializerSource

/-!
Preservation for a fragment of a body, before the final receiver exit
test. A statement may change the receiver and ordinary scalar parameters.
Pending paths describe which parts need not yet have values. Readiness
at the end of a loop body implies readiness for another test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {rest env : Env} {loc : Nat} {val : Value}
  {old mid store : Array Value} {c : Expr} {yes no body : List Stmt} {live : Bool}

/-- Fallthrough and bare return use the same cleanup. Neither owns
the receiver, and both must preserve all borrowed parameters. -/
theorem InitializerPost.cleanup (fd : FunDecl) (fuel : Nat)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (structs : PlainStructs prog) (unique : ("self" :: ps.map Param.name).Nodup)
    {m : Machine} {old : Array Value} {env : Env} (cells : ParamCells prog ps old rest)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (done : InitializerPost prog name [] rest loc old env m.store) :
    Executes (destroyOwned prog fuel env) m (fun _ => InitializerExit prog name rest loc old) := by
  obtain ⟨rfl, w, ready, held⟩ := done
  rw [destroyOwned_receiver]
  have after := (cells.setReceiver away w).overwrite held
  have ordinary := ParamCells.frame (fd := {fd with params := ps}) .flow after each
    (List.nodup_cons.mp unique).2 noDeinit structs
  apply (destroyOwnedScalar ordinary fuel).weaken
  rintro _ store ⟨clean, confined⟩
  exact ⟨w, ready, (Confined.ofOverwrites held).trans confined, clean.borrowed⟩

variable {v w z : VarState}

/-- Only a normal exit from the statement starts the remaining block.
A return from either part accounts for all earlier writes. -/
theorem InitializerRuns.cons {stmt : Stmt} {active : Bool}
    (tail : active = true → InitializerRuns prog name ps false w z live body)
    (step : ∀ (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
      InitializerCalls prog name n →
      InitializerInput prog name ps fresh v.uninit rest loc val m.store →
      ReceiverSafe prog name v val →
      Executes (execStmt prog n refs (receiverEnv name loc rest) stmt) m
        (fun env store => active = true ∧ InitializerReady prog name w rest loc m.store env store)
        (fun _ => InitializerExit prog name rest loc m.store)) :
    InitializerRuns prog name ps fresh v z live (stmt :: body) := by
  intro n refs m rest loc val calls input safe
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := calls.mono (Nat.le_succ n)
    rw [execBlock]
    apply (step n refs smaller input safe).bind
    rintro env state ⟨alive, done, prior⟩
    obtain ⟨w, next⟩ := done.next input
    rw [done.1]
    exact (tail alive n refs smaller next (prior w next.slot)).mono
      (fun _ _ result => ⟨result.1, done.trans result.2.1, result.2.2⟩) (fun _ _ => done.exit)

/-- Each branch begins after the test, including its effects on mutable
parameters. Only the selected branch executes. -/
theorem execInitializerIf
    (test : InitializerValueRuns prog name ps fresh v.uninit c .bool)
    (left : InitializerRuns prog name ps fresh v w live yes)
    (right : InitializerRuns prog name ps fresh v w live no)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : InitializerCalls prog name n)
    (input : InitializerInput prog name ps fresh v.uninit rest loc val m.store)
    (safe : ReceiverSafe prog name v val) :
    Executes (execStmt prog n refs (receiverEnv name loc rest) (.ifElse c yes no)) m
      (fun env store => live = true ∧ InitializerReady prog name w rest loc m.store env store)
      (fun _ => InitializerExit prog name rest loc m.store) := by
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := calls.mono (Nat.le_succ n)
    rw [execStmt]
    apply Executes.nested 1
    apply ((test input).2 calls.ordinary n (Nat.lt_succ_self _)).noReturn.bind
    rintro u state ⟨whole, grown⟩
    have post := input.post grown
    have next := input.overwrite grown
    cases whole.toScalar (.inr rfl) with
    | bool b =>
      have arm : InitializerRuns prog name ps fresh v w live (if b then yes else no) := by
        cases b
        · exact right
        · exact left
      simp only [asBool, pure_bind]
      have ran := (arm n refs smaller next safe).nested 1
      apply (ran.mono (fun _ _ h => h) (fun _ _ => post.exit)).bind
      exact fun _ _ done => Executes.pure ⟨done.1, ⟨rfl, (post.trans done.2.1).2⟩, done.2.2⟩

end MojoGrimoire.Soundness
