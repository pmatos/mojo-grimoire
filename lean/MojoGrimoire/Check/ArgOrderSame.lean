import MojoGrimoire.Check.CallCases

/-!
The checks that succeed alike (`SameOk`), the steps that agree so, and how
the implicit copy of a call's result commutes with the steps after the
call. `MojoGrimoire.Check.ArgOrderFacts` uses them to show that the order
of a call's errors changes no accepted program.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The checks `x` and `y` succeed from the same states, with the same
results and states. -/
def SameOk {α : Type} (x y : CheckM α) : Prop :=
  ∀ s v, x.run s = .ok v ↔ y.run s = .ok v

theorem SameOk.refl {α : Type} (x : CheckM α) : SameOk x x := fun _ _ => Iff.rfl

theorem SameOk.symm {α : Type} {x y : CheckM α} (h : SameOk x y) : SameOk y x :=
  fun s v => (h s v).symm

theorem SameOk.trans {α : Type} {x y z : CheckM α} (h : SameOk x y) (h' : SameOk y z) :
    SameOk x z :=
  fun s v => (h s v).trans (h' s v)

/-- Two checks that agree fail from the same states. -/
theorem SameOk.fails {α : Type} {x y : CheckM α} (h : SameOk x y) {s : State} {e : CheckError}
    (fail : x.run s = .error e) : ∃ e', y.run s = .error e' := by
  cases hy : y.run s with
  | error e' => exact ⟨e', rfl⟩
  | ok v => rw [(h s v).mpr hy] at fail; cases fail

theorem SameOk.bind {α β : Type} {x x' : CheckM α} {f f' : α → CheckM β} (h : SameOk x x')
    (hf : ∀ a, SameOk (f a) (f' a)) : SameOk (x >>= f) (x' >>= f') := by
  intro s v
  simp only [StateT.run_bind]
  cases hx : x.run s with
  | error e =>
    obtain ⟨e', hx'⟩ := h.fails hx
    rw [hx']
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | ok p =>
    rw [(h s p).mp hx]
    exact hf p.1 p.2 v

/-- A throw never succeeds. -/
theorem throw_never {β : Type} (e : CheckError) (s : State) (v : β × State) :
    (throw e : CheckM β).run s ≠ .ok v := nofun

/-- A check followed by one that never succeeds never succeeds. -/
theorem bind_never {α β : Type} (x : CheckM α) {f : α → CheckM β}
    (h : ∀ a s v, (f a).run s ≠ .ok v) (s : State) (v : β × State) : (x >>= f).run s ≠ .ok v := by
  intro ok
  rw [StateT.run_bind] at ok
  cases hx : x.run s with
  | error e => rw [hx] at ok; cases ok
  | ok p => rw [hx] at ok; exact h p.1 p.2 v ok

/-- A check under a handler that never succeeds succeeds as the check does. -/
theorem tryCatch_agrees {α : Type} (x : CheckM α) (h : CheckError → CheckM α)
    (never : ∀ e s v, (h e).run s ≠ .ok v) : SameOk (tryCatch x h) x := by
  intro s v
  show tryCatch (x.run s) (fun e => (h e).run s) = _ ↔ _
  cases hx : x.run s with
  | error e => exact ⟨fun ok => absurd ok (never e s v), fun h => (by cases h)⟩
  | ok p => exact Iff.rfl

/-- A deferred match succeeds as the match does. -/
theorem deferMatch_agrees {α : Type} (rest : CheckError → CheckM Unit) (x : CheckM α) :
    SameOk (deferMatch rest x) x :=
  tryCatch_agrees x _ fun _ s v => bind_never _ (fun _ => throw_never _) s v

theorem deferMatch?_agrees {α : Type} (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit)
    (x : CheckM α) : SameOk (deferMatch? rest typing x) x := by
  cases rest with
  | none => exact SameOk.refl x
  | some r => exact tryCatch_agrees x _ fun _ s v => bind_never _ (fun _ => throw_never _) s v

/-- A deferred literal argument succeeds as its match does. -/
theorem deferList?_agrees {α : Type} (retry : Bool) (rest : Option (CheckError → CheckM Unit))
    (typing : CheckM Unit) (x : CheckM α) : SameOk (deferList? retry rest typing x) x := by
  cases rest with
  | none =>
    cases retry
    · exact SameOk.refl x
    · exact tryCatch_agrees x _ fun _ s v => bind_never _ (fun _ => throw_never _) s v
  | some r => exact deferMatch?_agrees (some r) typing x

/-- The handler of `resultCopyLast` never succeeds. -/
theorem resultCopyLast_handler_fails (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty)
    (retry : CheckM Bool) (err : CheckError) (s : State) (v : Ty × State) :
    ((do
      if err matches .implicitCopy _ && e matches .call .. | .method .. then
        if ← retry then expectArg fit t (← tryCatch (check true) fun _ => throw err)
      throw err : CheckM Ty)).run s ≠ .ok v := by
  intro h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact throw_never _ _ _ h
    | exact bind_never retry (fun b s' v' => by
        split
        · exact bind_never _ (fun _ _ _ => bind_never _ (fun _ => throw_never _) _ _) _ _
        · exact throw_never _ _ _) s v h

/-- A check that succeeds from `s` exactly where another does is followed
by the same steps. -/
theorem bind_at {α β : Type} {x y : CheckM α} {s : State} (h : ∀ v, x.run s = .ok v ↔ y.run s = .ok v)
    (f : α → CheckM β) (w : β × State) : (x >>= f).run s = .ok w ↔ (y >>= f).run s = .ok w := by
  simp only [StateT.run_bind]
  cases hx : x.run s with
  | error e =>
    cases hy : y.run s with
    | error e' => exact ⟨fun h' => absurd h' nofun, fun h' => absurd h' nofun⟩
    | ok q => exact absurd ((h q).mpr hy) (by rw [hx]; nofun)
  | ok p => rw [(h p).mp hx]

theorem run_bind_ok {α β : Type} {x : CheckM α} {s s' : State} {a : α} (h : x.run s = .ok (a, s'))
    (f : α → CheckM β) : (x >>= f).run s = (f a).run s' := by
  rw [StateT.run_bind, h]; rfl

theorem requireImplicitCopy_run (prog : Program) (t : Ty) (s : State) :
    (requireImplicitCopy prog t).run s =
      if s.copyChecks && copyingOf prog t != .implicit then .error (.implicitCopy t) else .ok ((), s) := by
  unfold requireImplicitCopy
  split <;> rename_i h <;> simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift, h]

theorem expectArg_run (fit : Fit) (t u : Ty) (s : State) :
    (expectArg fit t u).run s =
      if t == u then .ok ((), s) else .error (fit.misfit (CheckError.typeMismatch t u)) := by
  unfold expectArg
  by_cases h : (t == u) = true
  · simp only [h, ite_true]; rfl
  · simp only [h]; rfl

/-- Recording an instantiated body keeps whether copies are checked. -/
theorem instCall_keeps (prog : Program) (f : Name) (s : State) :
    ∃ s', (instCall prog f).run s = .ok ((), s') ∧ s'.copyChecks = s.copyChecks := by
  unfold instCall instRecord
  cases hp : (s.phase == .inst) <;> cases calleeBody prog f <;> cases ha : s.allChecks <;>
    simp [hp, ha, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      MonadStateOf.set, StateT.set, pure, StateT.pure, Except.pure, Except.bind]

/-- The copy of a result commutes with a step that always succeeds and
keeps whether copies are checked. -/
theorem copy_commutes (prog : Program) (r : Ty) (x : CheckM Unit)
    (keeps : ∀ s, ∃ s', x.run s = .ok ((), s') ∧ s'.copyChecks = s.copyChecks) :
    SameOk (do requireImplicitCopy prog r; x; pure r) (do x; requireImplicitCopy prog r; pure r) := by
  intro s v
  obtain ⟨s', run, same⟩ := keeps s
  have e : (do requireImplicitCopy prog r; x; pure r : CheckM Ty).run s =
      (do x; requireImplicitCopy prog r; pure r : CheckM Ty).run s := by
    by_cases hc : (s.copyChecks && copyingOf prog r != .implicit) = true <;>
      simp only [StateT.run_bind, requireImplicitCopy_run, run, hc, ite_true, ite_false,
        Bool.false_eq_true] <;> simp only [bind, Except.bind] <;> simp only [run, same, hc, ite_true] <;>
        rfl
  rw [e]

/-- The copy of a method's result commutes with what follows the call: an
assignment to a slice fails either way, and nothing else fails. -/
theorem after_commutes (prog : Program) (r t : Ty) (p : Place) (m : Name) :
    SameOk (do requireImplicitCopy prog r; afterMethod prog t p m; pure r)
      (do afterMethod prog t p m; requireImplicitCopy prog r; pure r) := by
  unfold afterMethod
  split
  · intro s v
    constructor <;> intro run
    · exact absurd run (bind_never _ (fun _ _ _ ok => by cases ok) s v)
    · cases run
  · refine copy_commutes prog r _ fun s => ?_
    split
    · exact instCall_keeps prog _ s
    · exact ⟨s, rfl, rfl⟩

/-- The copy of a value commutes with the misfit of its type. -/
theorem expect_commutes (prog : Program) (fit : Fit) (t u : Ty) :
    SameOk (do requireImplicitCopy prog u; expectArg fit t u) (do expectArg fit t u; requireImplicitCopy prog u) := by
  intro s v
  have e : (do requireImplicitCopy prog u; expectArg fit t u : CheckM Unit).run s =
      (do expectArg fit t u; requireImplicitCopy prog u : CheckM Unit).run s ∨
      ((do requireImplicitCopy prog u; expectArg fit t u : CheckM Unit).run s ≠ .ok v ∧
       (do expectArg fit t u; requireImplicitCopy prog u : CheckM Unit).run s ≠ .ok v) := by
    by_cases hc : (s.copyChecks && copyingOf prog u != .implicit) = true <;>
      by_cases ht : (t == u) = true <;>
      simp only [StateT.run_bind, requireImplicitCopy_run, expectArg_run, hc, ht, ite_true, ite_false,
        Bool.false_eq_true] <;> simp only [bind, Except.bind, hc, ite_true] <;> simp
  rcases e with e | ⟨l, r⟩
  · rw [e]
  · exact ⟨fun h => absurd h l, fun h => absurd h r⟩

end MojoGrimoire.Check
