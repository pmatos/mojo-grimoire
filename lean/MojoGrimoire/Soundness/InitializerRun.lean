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

/-- A block runs from any compatible store, at any fuel at which
ordinary functions are safe to call with less fuel. -/
def InitializerRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (before after : List Path) (body : List Stmt) : Prop :=
  ∀ (fuel : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    (OpFunctions prog → SafeCalls prog fuel) →
    InitializerInput prog name ps fresh before rest loc val m.store →
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) body) m
      (InitializerPost prog name after rest loc m.store)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {rest env : Env} {loc : Nat} {val : Value}
  {old mid store : Array Value} {c : Expr} {yes no body : List Stmt}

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

/-- A block can promise less precise outgoing initialization. -/
theorem InitializerRuns.weaken (run : InitializerRuns prog name ps fresh before after body)
    (weaker : ∀ w, ReceiverPathReady prog (.struct name) after w →
      ReceiverPathReady prog (.struct name) target w) :
    InitializerRuns prog name ps fresh before target body := by
  intro n refs m rest loc val calls input
  apply (run n refs calls input).weaken
  rintro _ _ ⟨same, w, ready, held⟩
  exact ⟨same, w, weaker w ready, held⟩

/-- Once a statement has run, the rest of the block starts with its
receiver and scalar parameters. -/
theorem InitializerRuns.prepend {stmt : Stmt} (tail : InitializerRuns prog name ps false after target body)
    (step : ∀ (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
      (OpFunctions prog → SafeCalls prog n) →
      InitializerInput prog name ps fresh before rest loc val m.store →
      Executes (execStmt prog n refs (receiverEnv name loc rest) stmt) m
        (InitializerPost prog name after rest loc m.store)) :
    InitializerRuns prog name ps fresh before target (stmt :: body) := by
  intro n refs m rest loc val calls input
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execBlock]
    apply (step n refs smaller input).bind
    intro env state done
    obtain ⟨w, next⟩ := done.next input
    rw [done.1]
    exact (tail n refs smaller next).weaken fun _ _ result => done.trans result

/-- Each branch begins after the test, including its effects on mutable
parameters. Only the selected branch executes. -/
theorem execInitializerIf
    (test : InitializerValueRuns prog name ps fresh before c .bool)
    (left : InitializerRuns prog name ps fresh before after yes)
    (right : InitializerRuns prog name ps fresh before after no)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : OpFunctions prog → SafeCalls prog n)
    (input : InitializerInput prog name ps fresh before rest loc val m.store) :
    Executes (execStmt prog n refs (receiverEnv name loc rest) (.ifElse c yes no)) m
      (InitializerPost prog name after rest loc m.store) := by
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execStmt]
    apply Executes.nested 1
    apply ((test input).2 calls n (Nat.lt_succ_self _)).bind
    rintro w state ⟨whole, grown⟩
    have post := input.post grown
    have next := input.overwrite grown
    cases whole.toScalar (.inr rfl) with
    | bool b =>
      cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
      · apply ((right n refs smaller next).nested 1).bind
        exact fun _ _ done => Executes.pure ⟨rfl, (post.trans done).2⟩
      · apply ((left n refs smaller next).nested 1).bind
        exact fun _ _ done => Executes.pure ⟨rfl, (post.trans done).2⟩

/-- A loop test may change ordinary parameters even on its final,
false evaluation. Each completed iteration restores readiness at entry. -/
theorem execInitializerWhile
    (test : InitializerValueRuns prog name ps false before c .bool)
    (step : InitializerRuns prog name ps false before before body)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : OpFunctions prog → SafeCalls prog n)
    (input : InitializerInput prog name ps false before rest loc val m.store) :
    Executes (execWhile prog n refs (receiverEnv name loc rest) c body) m
      (InitializerPost prog name before rest loc m.store) := by
  induction n generalizing m val with
  | zero => exact Executes.out _ _
  | succ n ih =>
    have smaller := fun fragment => (calls fragment).mono (Nat.le_succ n)
    rw [execWhile]
    unfold loopTest
    apply ((test input).2 calls n (Nat.lt_succ_self _)).bind
    rintro w state ⟨whole, grown⟩
    have post := input.post grown
    cases whole.toScalar (.inr rfl) with
    | bool b =>
      cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
      · exact Executes.pure post
      · apply (step n refs smaller (input.overwrite grown)).iterate.bind
        rintro _ later ⟨rfl, _, done⟩
        simp only [ite_true]
        have result := post.trans done
        obtain ⟨w, next⟩ := result.next input
        exact (ih smaller next).weaken fun _ _ last => result.trans last

end MojoGrimoire.Soundness
