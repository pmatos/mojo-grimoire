import MojoGrimoireProofs.Soundness.ScalarCleanup

/-!
Leaving a block with a `return`. Each block that the `return` leaves
destroys the variables of its environment that hold a value: the parameters
first, then the locals. A block runs one statement at a time, so this
cleanup follows the statement that returned. A program of the fragments
raises no error and leaves nothing to die later.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The order in which a transfer destroys the variables adds none. -/
theorem unwindOrder_mem {env : Env} {e : Name × Binding}
    (mem : e ∈ (unwindOrder env).1 ∨ e ∈ (unwindOrder env).2) : e ∈ env := by
  have scope {x} (h : x ∈ env.takeWhile (·.1 != "$scope")) : x ∈ env :=
    (List.takeWhile_sublist _).subset h
  unfold unwindOrder at mem
  simp only [List.partition_eq_filter_filter, List.mem_reverse, List.mem_append] at mem
  rcases mem with h | h | h
  · exact scope (List.mem_filter.mp ((List.takeWhile_sublist _).subset h)).1
  · exact scope (List.mem_filter.mp (List.mem_of_mem_drop h)).1
  · exact scope (List.mem_filter.mp h).1

/-- Runs that each keep `held` keep it one after another. -/
theorem Executes.forEach {α : Type} {act : α → EvalM Unit} {held : Array Value → Prop} :
    (xs : List α) → (each : ∀ x ∈ xs, ∀ s : Machine, held s.store → Executes (act x) s fun _ => held) →
      ∀ m : Machine, held m.store → Executes (xs.forM act) m fun _ => held
  | [], _, _, h => by simpa using Executes.pure h
  | x :: xs, each, m, h => by
    change Executes (act x >>= fun _ => xs.forM act) m fun _ => held
    exact (each x List.mem_cons_self m h).bind fun _ s next =>
      Executes.forEach xs (fun y mem => each y (List.mem_cons_of_mem _ mem)) s next

/-- Changing the memory first is running the rest in the changed memory. -/
theorem runModifyBind {α : Type} (f : Machine → Machine) (next : PUnit → EvalM α) (m : Machine) :
    ((modify f : EvalM PUnit) >>= next).solo m = (next ⟨⟩).solo (f m) := rfl

/-- Reading the memory first hands it to the rest. -/
theorem runGetBind {α : Type} (next : Machine → EvalM α) (m : Machine) :
    ((get : EvalM Machine) >>= next).solo m = (next m).solo m := rfl

/-- A statement that ends goes on to the next one. One that returns destroys
the variables first, from the memory that the `return` left: each parameter,
and then the locals. -/
theorem Executes.unwindStep {env : Env} {release : Env → EvalM Unit} {destroy : Value → EvalM Unit}
    {drop : List Place → EvalM Unit} {s : Stmt} {rest : List Stmt} {step : EvalM Env} {m : Machine}
    {post : Env → Array Value → Prop} {ret ret' : Result → Array Value → Prop}
    (run : Executes step m post ret)
    (params : ∀ r, ∀ b ∈ (unwindOrder env).2, ∀ t : Machine, ret r t.store → Executes (release [b]) t fun _ => ret r)
    (locals : ∀ r (t : Machine), ret r t.store → Executes (release (unwindOrder env).1) t fun _ => ret' r) :
    Executes (Interp.unwindStep env release destroy drop s rest step) m post ret' := by
  intro depth writable
  unfold Interp.unwindStep
  rw [runReadBind]
  change ExecResult depth post ret' ((tryCatch step _ : EvalM Env).solo {m with depth, deferred := []})
  rw [runTryCatch]
  case exits => exact fun _ => rfl
  have prior := run depth writable
  generalize step.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, t⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | raised _ | restarted => exact prior.1.elim
    | returned r =>
      obtain ⟨⟨empty, held⟩, kept⟩ := prior
      let u : Machine := {t with depth := depth, raisedAt := none}
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure_unit, runModifyBind, runGetBind]
      change ExecResult depth post ret' ((_ : EvalM Env).solo u)
      have first := (Executes.forEach (act := fun b => release [b]) (held := ret r) (unwindOrder env).2.reverse
        (fun b mem => params r b (List.mem_reverse.mp mem))
        u held).run empty (kept trivial)
      rw [runReadBind]
      generalize ((unwindOrder env).2.reverse.forM fun b => release [b]).solo u = res at first ⊢
      obtain ⟨r1, v⟩ := res
      cases r1 with
      | error sig =>
        cases sig with
        | error e => cases e <;> first | exact ⟨trivial, nofun⟩ | exact first.1.elim
        | outside _ => exact ⟨trivial, nofun⟩
        | returned _ => exact first.1.2.elim
        | _ => exact first.1.elim
      | ok =>
        obtain ⟨⟨same, clear, writes⟩, between⟩ := first
        simp only [runModifyBind, runGetBind, clear]
        change ExecResult depth post ret' ((release (unwindOrder env).1 >>= fun _ => throw (.returned r) : EvalM Env).solo
          {v with deferred := []})
        have second := (locals r {v with deferred := []} between).run rfl writes
        rw [runReadBind]
        generalize (release (unwindOrder env).1).solo {v with deferred := []} = res at second ⊢
        obtain ⟨r2, w⟩ := res
        cases r2 with
        | error sig =>
          cases sig with
          | error e => cases e <;> first | exact ⟨trivial, nofun⟩ | exact second.1.elim
          | outside _ => exact ⟨trivial, nofun⟩
          | returned _ => exact second.1.2.elim
          | _ => exact second.1.elim
        | ok => exact ⟨⟨second.1.2.1, second.2⟩, fun _ => second.1.2.2⟩
    | error e => cases e <;> first | exact ⟨trivial, nofun⟩ | exact prior.1.elim
    | outside _ => exact ⟨trivial, nofun⟩
    | exited _ => exact prior.1.elim

/-- Destroying some of the variables of an environment whose cells can be
cleaned changes only their cells, and leaves the rest ready for the same. -/
theorem destroyOwnedSome {prog : Program} {env entries : Env} {m : Machine} (included : ∀ b ∈ entries, b ∈ env)
    (bindings : CleanupBindings prog m.store env) (owners : Owners env) (fuel : Nat) :
    Executes (destroyOwned prog fuel entries) m
      (fun _ store => CleanupBindings prog store env ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    exact (cleanupEach prog n env entries.reverse (fun b mem => included b (List.mem_reverse.mp mem)) owners m
      bindings).nested 1

/-- If no struct changed, every list of allowed paths suffices. -/
theorem Confined.allow {env result old new} (h : Confined env result old new) (fields : List Ref) :
    ConfinedTo fields env result old new := by
  refine ⟨h.size, h.outside, fun slot => ?_, h.fresh⟩
  exact .same slot ((h.structs slot).unchanged (by simp))

/-- The variables around a scope can be cleaned when all can. -/
theorem CleanupBindings.suffix {prog : Program} {new env : Env} {store : Array Value}
    (h : CleanupBindings prog store (new ++ env)) : CleanupBindings prog store env :=
  fun b mem => h b (by rw [named_append]; exact List.mem_append_right _ mem)

/-- The variables around a scope agree on who owns a cell when all do. -/
theorem Owners.suffix {new env : Env} (h : Owners (new ++ env)) : Owners env :=
  fun a ha b hb => h a (by rw [named_append]; exact List.mem_append_right _ ha)
    b (by rw [named_append]; exact List.mem_append_right _ hb)

/-- A condition that is no head of a guarded block does not head the cases of
a `match`. -/
theorem notCases {c : Expr} (plain : ∀ g, (g == "$finally" || g == "$try" || g == "$cases") = true → c ≠ .call g []) :
    (c == casesHead) = false :=
  Bool.eq_false_iff.mpr fun same => plain "$cases" (by decide) ((Expr.beq_iff _ _).mp same)

/-- An `if` whose condition is no head of a guarded block runs one of its two
branches. -/
theorem runBranches_test {c : Expr} (plain : ∀ g, (g == "$finally" || g == "$try" || g == "$cases") = true → c ≠ .call g [])
    (env : Env) (test : Expr → EvalM Value) (run : Env → List Stmt → EvalM Env) (a b : List Stmt) :
    runBranches env test run c a b = (do
      let blk := if ← asBool (← test c) then a else b
      discard (nested 1 (run env blk))
      pure env) := by
  unfold runBranches
  split
  · exact absurd rfl (plain _ (by decide))
  · exact absurd rfl (plain _ (by decide))
  · exact absurd rfl (plain _ (by decide))
  · rfl

/-- The mark of a body names no variable, so what may change around it is what
may change without it. -/
theorem ConfinedTo.unmark {fields : List Ref} {env : Env} {old new : Array Value}
    (h : ConfinedTo fields (frameMark :: env) (frameMark :: env) old new) : ConfinedTo fields env env old new :=
  ⟨h.size, h.outside, h.structs, h.fresh⟩

end MojoGrimoire.Soundness
