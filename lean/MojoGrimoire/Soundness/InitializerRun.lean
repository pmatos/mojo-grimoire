import MojoGrimoire.Soundness.InitializerSource

/-!
Preservation for a fragment of a body, before the final receiver exit
test. A statement may change the receiver and ordinary scalar parameters.
Pending paths describe which parts need not yet have values. Readiness
at the end of a loop body implies readiness for another test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The resulting receiver is ready at the outgoing pending paths.
The receiver update is separate from effects on ordinary parameters. -/
def InitializerPost (prog : Program) (name : Name) (paths : List Path)
    (rest : Env) (loc : Nat) (old : Array Value) (env : Env) (store : Array Value) : Prop :=
  env = receiverEnv name loc rest ∧ ∃ w, ReceiverPathReady prog (.struct name) paths w ∧
    Overwrites rest (old.setIfInBounds loc w) store

/-- After cleanup the receiver has no pending paths. Remaining changes
are confined to parameter cells and fresh cells, and borrowed parameters
still hold whole values. -/
def InitializerExit (prog : Program) (name : Name) (rest : Env) (loc : Nat)
    (old : Array Value) (store : Array Value) : Prop :=
  ∃ w, ReceiverPathReady prog (.struct name) [] w ∧
    Confined rest rest (old.setIfInBounds loc w) store ∧ Borrowed prog rest store

/-- A block runs from any compatible store, at any fuel at which
ordinary functions are safe to call with less fuel. -/
def InitializerRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (before after : List Path) (live : Bool) (body : List Stmt) : Prop :=
  ∀ (fuel : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    (OpFunctions prog → SafeCalls prog fuel) →
    InitializerInput prog name ps fresh before rest loc val m.store →
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) body) m
      (fun env store => live = true ∧ InitializerPost prog name after rest loc m.store env store)
      (fun _ => InitializerExit prog name rest loc m.store)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {rest env : Env} {loc : Nat} {val : Value}
  {old mid store : Array Value} {c : Expr} {yes no body : List Stmt} {live : Bool}

/-- Only ordinary scalar parameters may have changed. -/
theorem InitializerInput.overwrite (input : InitializerInput prog name ps fresh before rest loc val old)
    (grown : Overwrites rest old store) : InitializerInput prog name ps fresh before rest loc val store :=
  ⟨input.cells.overwrite grown, input.away,
    (grown.outside (getElem?_eq_some_iff.mp input.slot).choose input.away).trans input.slot,
    input.ready, input.empty⟩

theorem InitializerInput.post (input : InitializerInput prog name ps fresh before rest loc val old)
    (grown : Overwrites rest old store) :
    InitializerPost prog name before rest loc old (receiverEnv name loc rest) store := by
  obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp input.slot
  exact ⟨rfl, val, input.ready, by simpa [Array.setIfInBounds, lt, ← eq] using grown⟩

/-- A block that may have written the receiver supplies an input for
the next block, which need no longer have an empty receiver. -/
theorem InitializerPost.next (done : InitializerPost prog name after rest loc old env store)
    (input : InitializerInput prog name ps fresh before rest loc val old) :
    ∃ w, InitializerInput prog name ps false after rest loc w store := by
  obtain ⟨_, w, ready, grown⟩ := done
  have lt := (getElem?_eq_some_iff.mp input.slot).choose
  exact ⟨w, (input.cells.setReceiver input.away w).overwrite grown, input.away,
    (grown.outside (by simpa using lt) input.away).trans (Array.getElem?_setIfInBounds_self_of_lt lt),
    ready, by simp⟩

theorem InitializerPost.trans {env' : Env} (first : InitializerPost prog name after rest loc old env mid)
    (second : InitializerPost prog name target rest loc mid env' store) :
    InitializerPost prog name target rest loc old env' store := by
  obtain ⟨_, _, _, earlier⟩ := first
  obtain ⟨same, w, ready, later⟩ := second
  have prior := earlier.setReceiver loc w
  rw [Array.setIfInBounds_setIfInBounds] at prior
  exact ⟨same, w, ready, prior.trans later⟩

/-- Writes before an early return may change the same parameters and
receiver as the return itself. The final receiver supersedes the prior one. -/
theorem InitializerPost.exit (first : InitializerPost prog name after rest loc old env mid)
    (second : InitializerExit prog name rest loc mid store) :
    InitializerExit prog name rest loc old store := by
  obtain ⟨_, _, _, earlier⟩ := first
  obtain ⟨w, ready, later, borrowed⟩ := second
  have prior := earlier.setReceiver loc w
  rw [Array.setIfInBounds_setIfInBounds] at prior
  exact ⟨w, ready, (Confined.ofOverwrites prior).trans later, borrowed⟩

/-- A block can promise less precise outgoing initialization. -/
theorem InitializerRuns.weaken (run : InitializerRuns prog name ps fresh before after live body)
    (weaker : ∀ w, ReceiverPathReady prog (.struct name) after w →
      ReceiverPathReady prog (.struct name) target w) :
    InitializerRuns prog name ps fresh before target live body := by
  intro n refs m rest loc val calls input
  apply (run n refs calls input).weaken
  rintro _ _ ⟨alive, same, w, ready, held⟩
  exact ⟨alive, same, w, weaker w ready, held⟩

/-- A returning arm has no fallthrough obligations at the join. -/
theorem InitializerRuns.dead (run : InitializerRuns prog name ps fresh before after false body) :
    InitializerRuns prog name ps fresh before target live body := by
  intro n refs m rest loc val calls input
  exact (run n refs calls input).weaken fun _ _ h => by cases h.1

/-- Only a normal exit from the statement starts the remaining block.
A return from either part accounts for all earlier writes. -/
theorem InitializerRuns.cons {stmt : Stmt} {active : Bool}
    (tail : active = true → InitializerRuns prog name ps false after target live body)
    (step : ∀ (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
      (OpFunctions prog → SafeCalls prog n) →
      InitializerInput prog name ps fresh before rest loc val m.store →
      Executes (execStmt prog n refs (receiverEnv name loc rest) stmt) m
        (fun env store => active = true ∧ InitializerPost prog name after rest loc m.store env store)
        (fun _ => InitializerExit prog name rest loc m.store)) :
    InitializerRuns prog name ps fresh before target live (stmt :: body) := by
  intro n refs m rest loc val calls input
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execBlock]
    apply (step n refs smaller input).bind
    rintro env state ⟨alive, done⟩
    obtain ⟨w, next⟩ := done.next input
    rw [done.1]
    exact (tail alive n refs smaller next).mono
      (fun _ _ result => ⟨result.1, done.trans result.2⟩) (fun _ _ => done.exit)

/-- Each branch begins after the test, including its effects on mutable
parameters. Only the selected branch executes. -/
theorem execInitializerIf
    (test : InitializerValueRuns prog name ps fresh before c .bool)
    (left : InitializerRuns prog name ps fresh before after live yes)
    (right : InitializerRuns prog name ps fresh before after live no)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : OpFunctions prog → SafeCalls prog n)
    (input : InitializerInput prog name ps fresh before rest loc val m.store) :
    Executes (execStmt prog n refs (receiverEnv name loc rest) (.ifElse c yes no)) m
      (fun env store => live = true ∧ InitializerPost prog name after rest loc m.store env store)
      (fun _ => InitializerExit prog name rest loc m.store) := by
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execStmt]
    apply Executes.nested 1
    apply ((test input).2 calls n (Nat.lt_succ_self _)).noReturn.bind
    rintro w state ⟨whole, grown⟩
    have post := input.post grown
    have next := input.overwrite grown
    cases whole.toScalar (.inr rfl) with
    | bool b =>
      have arm : InitializerRuns prog name ps fresh before after live (if b then yes else no) := by
        cases b
        · exact right
        · exact left
      simp only [asBool, pure_bind]
      have ran := (arm n refs smaller next).nested 1
      apply (ran.mono (fun _ _ h => h) (fun _ _ => post.exit)).bind
      exact fun _ _ done => Executes.pure ⟨done.1, rfl, (post.trans done.2).2⟩

/-- A loop test may change ordinary parameters even on its final,
false evaluation. Each completed iteration restores readiness at entry. -/
theorem execInitializerWhile
    (test : InitializerValueRuns prog name ps false before c .bool)
    (step : InitializerRuns prog name ps false before before live body)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : OpFunctions prog → SafeCalls prog n)
    (input : InitializerInput prog name ps false before rest loc val m.store) :
    Executes (execWhile prog n refs (receiverEnv name loc rest) c body) m
      (InitializerPost prog name before rest loc m.store)
      (fun _ => InitializerExit prog name rest loc m.store) := by
  induction n generalizing m val with
  | zero => exact Executes.out _ _
  | succ n ih =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execWhile]
    unfold loopTest
    apply ((test input).2 calls n (Nat.lt_succ_self _)).noReturn.bind
    rintro w state ⟨whole, grown⟩
    have post := input.post grown
    cases whole.toScalar (.inr rfl) with
    | bool b =>
      cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
      · exact Executes.pure post
      · have ran := (step n refs smaller (input.overwrite grown)).iterate
        apply (ran.mono (fun _ _ h => h) (fun _ _ => post.exit)).bind
        rintro _ later ⟨rfl, _, _, done⟩
        simp only [ite_true]
        have result := post.trans done
        obtain ⟨w, next⟩ := result.next input
        exact (ih smaller next).mono (fun _ _ => result.trans) (fun _ _ => result.exit)

end MojoGrimoire.Soundness
