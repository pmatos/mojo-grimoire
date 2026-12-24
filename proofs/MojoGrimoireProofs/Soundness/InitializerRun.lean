import MojoGrimoireProofs.Soundness.InitializerSource
import MojoGrimoireProofs.Soundness.Unwind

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

/-- At an exit the receiver has no pending paths. Remaining changes
are confined to parameter cells and fresh cells, and each block that the
exit leaves can still clean up: borrowed parameters hold whole values. -/
def InitializerExit (prog : Program) (name : Name) (rest : Env) (loc : Nat)
    (old : Array Value) (store : Array Value) : Prop :=
  ∃ w, ReceiverPathReady prog (.struct name) [] w ∧
    Confined rest rest (old.setIfInBounds loc w) store ∧ CleanupBindings prog store rest ∧ Owners rest

/-- Even at a join with pending paths, permission to end the receiver
means it is either entirely empty or a whole value. -/
def ReceiverSafe (prog : Program) (name : Name) (v : VarState) (w : Value) : Prop :=
  ReceiverMayEnd prog v → w.empty = true ∨ WholeValue prog (.struct name) w

/-- On fallthrough, the value at the receiver cell meets the lifetime
obligation of the outgoing record as well as its path obligations. -/
def InitializerReady (prog : Program) (name : Name) (v : VarState)
    (rest : Env) (loc : Nat) (old : Array Value) (env : Env) (store : Array Value) : Prop :=
  InitializerPost prog name v.uninit rest loc old env store ∧
    ∀ w, store[loc]? = some w → ReceiverSafe prog name v w

/-- At each call the ordinary functions and this same initializer
are available at strictly smaller fuel. -/
structure InitializerCalls (prog : Program) (name : Name) (fuel : Nat) : Prop where
  ordinary : OpFunctions prog → SafeCalls prog fuel
  recur : ∀ ⦃sd : StructDecl⦄ ⦃fd : FunDecl⦄, Check.Declares prog name sd →
    sd.init = some fd → fd.name = "__init__" ∧ SafeInitializerBody prog sd fd fuel

/-- Descending into a statement or expression preserves both allowances. -/
theorem InitializerCalls.mono {prog : Program} {name : Name} {fuel k : Nat}
    (calls : InitializerCalls prog name fuel) (le : k ≤ fuel) : InitializerCalls prog name k :=
  ⟨fun fragment => (calls.ordinary fragment).mono le, fun _ _ found init =>
    ⟨(calls.recur found init).1, fun n lt => (calls.recur found init).2 n (Nat.lt_of_lt_of_le lt le)⟩⟩

/-- A block runs from any compatible store, at any fuel at which
ordinary functions and recursive constructions are safe with less fuel. -/
def InitializerRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (before after : VarState) (live : Bool) (body : List Stmt) : Prop :=
  ∀ (fuel : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerCalls prog name fuel →
    InitializerInput prog name ps fresh before.uninit rest loc val m.store →
    ReceiverSafe prog name before val →
    Executes (execBlock prog fuel refs (receiverEnv name loc rest) body) m
      (fun env store => live = true ∧ InitializerReady prog name after rest loc m.store env store)
      (fun _ => InitializerExit prog name rest loc m.store)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {before after target : List Path} {rest env : Env} {loc : Nat} {val : Value}
  {old mid store : Array Value} {c : Expr} {yes no body : List Stmt} {live : Bool}

/-- Only ordinary scalar parameters may have changed. -/
theorem InitializerInput.overwrite (input : InitializerInput prog name ps fresh before rest loc val old)
    (grown : Overwrites rest old store) : InitializerInput prog name ps fresh before rest loc val store :=
  ⟨input.cells.overwrite grown, input.away,
    (grown.outside (getElem?_eq_some_iff.mp input.slot).choose fun b mem => input.away b (mem_of_named mem)).trans input.slot,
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
    (grown.outside (by simpa using lt) fun b mem => input.away b (mem_of_named mem)).trans (Array.getElem?_setIfInBounds_self_of_lt lt),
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
  obtain ⟨w, ready, later, kept⟩ := second
  have prior := earlier.setReceiver loc w
  rw [Array.setIfInBounds_setIfInBounds] at prior
  exact ⟨w, ready, (Confined.ofOverwrites prior).trans later, kept⟩

/-- Destroying some of the variables keeps what the step for each owned one
keeps. -/
theorem destroyOwnedKeeps {kept : Array Value → Prop} (fuel : Nat) (entries : Env)
    (each : ∀ b ∈ entries, b.2.owned = true → ∀ k (t : Machine), kept t.store →
      Executes (destroyRef b.2.ref (destroy prog k) (ifPresent := true)) t fun _ => kept) {m : Machine}
    (held : kept m.store) : Executes (destroyOwned prog fuel entries) m fun _ => kept := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [destroyOwned]
    apply Executes.nested 1
    have each : ∀ b ∈ entries.reverse, b.2.owned = true → ∀ k (t : Machine), kept t.store →
        Executes (destroyRef b.2.ref (destroy prog k) (ifPresent := true)) t fun _ => kept :=
      fun b mem => each b (List.mem_reverse.mp mem)
    generalize entries.reverse = order at each
    induction order generalizing m with
    | nil => exact Executes.pure held
    | cons e later ih =>
      rw [List.forM]
      refine Executes.bind (q := fun _ => kept) ?_ fun _ _ next => ih next fun b mem => each b (.tail _ mem)
      cases owned : e.2.owned with
      | false => simp only [owned, Bool.false_eq_true, ite_false]; exact Executes.pure held
      | true => simp only [owned, ite_true]; exact each e (.head _) owned n m held

/-- Destroying an owned parameter keeps the state of an exit. -/
theorem InitializerExit.destroys {b : Name × Binding} (mem : b ∈ rest) (owned : b.2.owned = true) (k : Nat)
    (t : Machine) (held : InitializerExit prog name rest loc old t.store) :
    Executes (destroyRef b.2.ref (destroy prog k) (ifPresent := true)) t
      fun _ => InitializerExit prog name rest loc old := by
  obtain ⟨w, ready, confined, bindings, owners⟩ := held
  have inside : b ∈ named rest := by
    by_cases inside : b ∈ named rest
    · exact inside
    · rw [owned_of_unnamed mem inside] at owned; cases owned
  have step := cleanupRoot (fuel := k) bindings owners inside
  simp only [owned, ite_true] at step
  exact step.weaken fun _ _ ⟨clean, more⟩ => ⟨w, ready, confined.trans more, clean, owners⟩

/-- Only an ordinary parameter is owned: neither the mark of the body nor the
receiver is. -/
theorem owned_receiverEnv {b : Name × Binding} (mem : b ∈ receiverEnv name loc rest) (owned : b.2.owned = true) :
    b ∈ rest := by
  simp only [receiverEnv, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · cases owned
  · cases owned
  · exact mem

/-- A block that an exit leaves destroys variables of the initializer, and
keeps the state of the exit. -/
theorem InitializerExit.release {entries : Env} (included : ∀ b ∈ entries, b ∈ receiverEnv name loc rest) (fuel : Nat)
    {m : Machine} (held : InitializerExit prog name rest loc old m.store) :
    Executes (destroyOwned prog fuel entries) m fun _ => InitializerExit prog name rest loc old :=
  destroyOwnedKeeps fuel entries (fun b mem owned k t => InitializerExit.destroys
    (owned_receiverEnv (included b mem) owned) owned k t) held

/-- A statement of an initializer that ends an exit cleans up on its way out. -/
theorem InitializerExit.unwound {n : Nat} {drop : List Place → EvalM Unit} {destroy : Value → EvalM Unit}
    {s : Stmt} {later : List Stmt} {step : EvalM Env} {m : Machine} {post : Env → Array Value → Prop}
    (run : Executes step m post fun _ => InitializerExit prog name rest loc old) :
    Executes (unwindStep (receiverEnv name loc rest) (destroyOwned prog n) destroy drop s later step) m post
      fun _ => InitializerExit prog name rest loc old :=
  run.unwindStep (fun _ _ mem _ held => held.release (List.forall_mem_singleton.mpr (unwindOrder_mem (.inr mem))) n)
    (fun _ _ held => held.release (fun _ mem => unwindOrder_mem (.inl mem)) n)

/-- A bare return reaches an exit with a receiver that has no pending paths. -/
theorem InitializerPost.finish (fd : FunDecl)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (structs : PlainStructs prog) (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup)
    {store old : Array Value} {env : Env} (cells : ParamCells prog ps old rest)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (done : InitializerPost prog name [] rest loc old env store) : InitializerExit prog name rest loc old store := by
  obtain ⟨rfl, w, ready, held⟩ := done
  have after := (cells.setReceiver away w).overwrite held
  have ordinary := ParamCells.frame (fd := {fd with params := ps}) .flow after each
    (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2 noDeinit structs
  exact ⟨w, ready, Confined.ofOverwrites held, ordinary.cleanupBindings, ordinary.owners⟩

/-- Fallthrough and bare return use the same cleanup. Neither owns
the receiver, and both must preserve all borrowed parameters. -/
theorem InitializerPost.cleanup (fd : FunDecl) (fuel : Nat)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (structs : PlainStructs prog) (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup)
    {m : Machine} {old : Array Value} {env : Env} (cells : ParamCells prog ps old rest)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (done : InitializerPost prog name [] rest loc old env m.store) :
    Executes (destroyOwned prog fuel env) m (fun _ => InitializerExit prog name rest loc old) := by
  have same := done.1
  subst same
  exact (done.finish fd each noDeinit structs unique cells away).release (fun _ mem => mem) fuel

variable {v w z : VarState}

/-- Effects on ordinary parameters preserve the receiver lifetime. -/
theorem InitializerInput.preserve (input : InitializerInput prog name ps fresh v.uninit rest loc val old)
    (safe : ReceiverSafe prog name v val) (grown : Overwrites rest old store) :
    InitializerReady prog name v rest loc old (receiverEnv name loc rest) store := by
  refine ⟨input.post grown, ?_⟩
  intro u slot
  cases Option.some.inj (slot.symm.trans (input.overwrite grown).slot)
  exact safe

/-- A loop may start each iteration with the joined record. -/
theorem InitializerRuns.start (run : InitializerRuns prog name ps fresh v w live body)
    (same : z.uninit = v.uninit) (allow : ReceiverMayEnd prog v → ReceiverMayEnd prog z) :
    InitializerRuns prog name ps fresh z w live body := by
  intro n refs m rest loc val calls input safe
  rw [same] at input
  exact run n refs calls input (fun h => safe (allow h))

/-- A block can promise less precise outgoing initialization. Permission
to end the new record must imply permission to end the old one. -/
theorem InitializerRuns.weaken (run : InitializerRuns prog name ps fresh v w live body)
    (weaker : ∀ u, ReceiverPathReady prog (.struct name) w.uninit u →
      ReceiverPathReady prog (.struct name) z.uninit u)
    (allow : ReceiverMayEnd prog z → ReceiverMayEnd prog w) :
    InitializerRuns prog name ps fresh v z live body := by
  intro n refs m rest loc val calls input safe
  apply (run n refs calls input safe).weaken
  rintro _ _ ⟨alive, ⟨same, u, ready, held⟩, prior⟩
  exact ⟨alive, ⟨same, u, weaker u ready, held⟩, fun x slot h => prior x slot (allow h)⟩

/-- A returning arm has no fallthrough obligations at the join. -/
theorem InitializerRuns.dead (run : InitializerRuns prog name ps fresh v w false body) :
    InitializerRuns prog name ps fresh v z live body := by
  intro n refs m rest loc val calls input safe
  exact (run n refs calls input safe).weaken fun _ _ h => by cases h.1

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
    apply (InitializerExit.unwound (step n refs smaller input safe)).bind
    rintro env state ⟨alive, done, prior⟩
    obtain ⟨w, next⟩ := done.next input
    rw [done.1]
    exact (tail alive n refs smaller next (prior w next.slot)).mono
      (fun _ _ result => ⟨result.1, done.trans result.2.1, result.2.2⟩) (fun _ _ => done.exit)

/-- Each branch begins after the test, including its effects on mutable
parameters. Only the selected branch executes, and a literal test selects
the branch it states. -/
theorem execInitializerIf (plain : ∀ g, (g == "$finally" || g == "$try" || g == "$cases") = true → c ≠ .call g [])
    (test : InitializerTestRuns prog name ps fresh v.uninit c)
    (left : canTake c true = true → InitializerRuns prog name ps fresh v w live yes)
    (right : canTake c false = true → InitializerRuns prog name ps fresh v w live no)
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
    rw [execStmt, show (Stmt.ifElse c yes no).unmade? = none from rfl]
    apply Executes.nested 1
    dsimp only
    rw [runBranches_test plain]
    apply (test input calls.ordinary n (Nat.lt_succ_self _)).noReturn.bind
    rintro _ state ⟨⟨b, rfl, taken⟩, grown⟩
    have post := input.post grown
    have next := input.overwrite grown
    have arm : InitializerRuns prog name ps fresh v w live (if b then yes else no) := by
      cases b
      · exact right taken
      · exact left taken
    simp only [asBool, pure_bind]
    have ran := (arm n refs smaller next safe).nested 1
    apply (ran.mono (fun _ _ h => h) (fun _ _ => post.exit)).discard.bind
    exact fun _ _ ⟨_, done⟩ => Executes.pure ⟨done.1, ⟨rfl, (post.trans done.2.1).2⟩, done.2.2⟩

/-- A loop test may change ordinary parameters even on its final,
false evaluation. Each completed iteration restores readiness at entry.
The loop ends only where its test can be false. -/
theorem execInitializerWhile
    (test : InitializerTestRuns prog name ps false v.uninit c)
    (step : canTake c true = true → InitializerRuns prog name ps false v v live body)
    (n : Nat) (refs : Bool) ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄
    (calls : InitializerCalls prog name n)
    (input : InitializerInput prog name ps false v.uninit rest loc val m.store)
    (safe : ReceiverSafe prog name v val) :
    Executes (execWhile prog n refs (receiverEnv name loc rest) c body) m
      (fun env store => canTake c false = true ∧ InitializerReady prog name v rest loc m.store env store)
      (fun _ => InitializerExit prog name rest loc m.store) := by
  induction n generalizing m val with
  | zero => exact Executes.out _ _
  | succ n ih =>
    have smaller := calls.mono (Nat.le_succ n)
    rw [execWhile]
    rw [loopTest_eq]
    apply (test input calls.ordinary n (Nat.lt_succ_self _)).noReturn.bind
    rintro _ state ⟨⟨b, rfl, taken⟩, grown⟩
    have post := input.post grown
    cases b <;> simp only [asBool, pure_bind, Bool.false_eq_true, ite_false, ite_true]
    · exact Executes.pure ⟨taken, input.preserve safe grown⟩
    · have ran := (step taken n refs smaller (input.overwrite grown) safe).iterate
      apply (ran.mono (fun _ _ h => h) (fun _ _ => post.exit)).bind
      rintro _ later ⟨rfl, _, _, done, prior⟩
      simp only [ite_true]
      have result := post.trans done
      obtain ⟨w, next⟩ := result.next input
      exact (ih smaller next (prior w next.slot)).mono (fun _ _ h => ⟨h.1, result.trans h.2.1, h.2.2⟩) (fun _ _ => result.exit)

end MojoGrimoire.Soundness
