import MojoGrimoire.Check.Expr

/-!
The order of a call's errors changes no accepted program. Two checks
agree (`Agrees`) when each succeeds exactly where the other does, with the
same result and state; they may fail with different errors. A deferred
match agrees with the match (`deferMatch_agrees`), and so do the checks of
an argument whose match waits and of the same argument checked on its own
(`passExprArg_agrees`, `passTransferArg_agrees`). So what is proved of a
check that succeeds carries over (#335).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The checks `x` and `y` succeed from the same states, with the same
results and states. -/
def Agrees {α : Type} (x y : CheckM α) : Prop :=
  ∀ s v, x.run s = .ok v ↔ y.run s = .ok v

theorem Agrees.refl {α : Type} (x : CheckM α) : Agrees x x := fun _ _ => Iff.rfl

theorem Agrees.symm {α : Type} {x y : CheckM α} (h : Agrees x y) : Agrees y x :=
  fun s v => (h s v).symm

theorem Agrees.trans {α : Type} {x y z : CheckM α} (h : Agrees x y) (h' : Agrees y z) :
    Agrees x z :=
  fun s v => (h s v).trans (h' s v)

/-- Two checks that agree fail from the same states. -/
theorem Agrees.fails {α : Type} {x y : CheckM α} (h : Agrees x y) {s : State} {e : CheckError}
    (fail : x.run s = .error e) : ∃ e', y.run s = .error e' := by
  cases hy : y.run s with
  | error e' => exact ⟨e', rfl⟩
  | ok v => rw [(h s v).mpr hy] at fail; cases fail

theorem Agrees.bind {α β : Type} {x x' : CheckM α} {f f' : α → CheckM β} (h : Agrees x x')
    (hf : ∀ a, Agrees (f a) (f' a)) : Agrees (x >>= f) (x' >>= f') := by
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

/-- A check followed by a throw never succeeds. -/
theorem bind_throw_fails {α β : Type} (x : CheckM α) (f : α → CheckError) (s : State) (v : β × State) :
    (x >>= fun a => (throw (f a) : CheckM β)).run s ≠ .ok v := by
  intro h
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h

/-- A check under a handler that never succeeds succeeds as the check does. -/
theorem tryCatch_agrees {α : Type} (x : CheckM α) (h : CheckError → CheckM α)
    (never : ∀ e s v, (h e).run s ≠ .ok v) : Agrees (tryCatch x h) x := by
  intro s v
  show tryCatch (x.run s) (fun e => (h e).run s) = _ ↔ _
  cases hx : x.run s with
  | error e => exact ⟨fun ok => absurd ok (never e s v), fun h => (by cases h)⟩
  | ok p => exact Iff.rfl

/-- A deferred match succeeds as the match does. -/
theorem deferMatch_agrees {α : Type} (typing : CheckM Unit) (rest : CheckError → CheckM Unit)
    (x : CheckM α) : Agrees (deferMatch typing rest x) x :=
  tryCatch_agrees x _ fun _ s v => bind_throw_fails _ id s v

theorem deferMatch?_agrees {α : Type} (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit)
    (x : CheckM α) : Agrees (deferMatch? rest typing x) x := by
  cases rest with
  | none => exact Agrees.refl x
  | some r => exact deferMatch_agrees typing r x

theorem deferMatch?_none {α : Type} (typing : CheckM Unit) (x : CheckM α) :
    deferMatch? none typing x = x := rfl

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

/-- Checking an argument's value with its match deferred succeeds as
`resultCopyLast` does. -/
theorem resultArg_agrees (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (rest : CheckError → CheckM Unit) :
    Agrees (resultArg e fit t check retry rest) (resultCopyLast e fit t check retry) := by
  unfold resultArg resultCopyLast
  refine (Agrees.bind (tryCatch_agrees _ _ fun _ s v => bind_throw_fails _ id s v)
    fun u => deferMatch_agrees _ _ _).trans ?_
  refine (Agrees.bind (tryCatch_agrees _ _ fun err s v => ?_) fun _ => Agrees.refl _).symm
  exact resultCopyLast_handler_fails e fit t check retry err s v

theorem valueArg_agrees (rest : Option (CheckError → CheckM Unit)) (e : Expr) (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    Agrees (valueArg rest e fit t check retry) (resultCopyLast e fit t check retry) := by
  cases rest with
  | none => exact Agrees.refl _
  | some r => exact resultArg_agrees e fit t check retry r

theorem valueArg_none (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    valueArg none e fit t check retry = resultCopyLast e fit t check retry := rfl

/-- Proves that two checks of the same form agree, where one defers the
matches of an argument that the other does not (`deferMatch?`), step by
step. -/
macro "agrees_steps" : tactic => `(tactic| repeat' (first
  | (with_reducible exact deferMatch?_agrees _ _ _)
  | (with_reducible exact (deferMatch?_agrees _ _ _).trans (deferMatch?_agrees _ _ _).symm)
  | (with_reducible exact valueArg_agrees _ _ _ _ _ _)
  | (with_reducible exact (valueArg_agrees _ _ _ _ _ _).trans (valueArg_agrees _ _ _ _ _ _).symm)
  | (with_reducible exact Agrees.refl _)
  | (with_reducible refine Agrees.bind ?_ fun _ => ?_)
  | split))

/-- A value argument whose match waits succeeds as the same argument
checked on its own does. -/
theorem passExprArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer typing typing' : CheckM Unit)
    (rest : Option (CheckError → CheckM Unit)) :
    Agrees (passExprArg prog fit callee prm e check mutableTransfer typing rest)
      (passExprArg prog fit callee prm e check mutableTransfer typing' none) := by
  unfold passExprArg
  dsimp only
  agrees_steps

/-- A transfer argument whose match waits succeeds as the same argument
checked on its own does. -/
theorem passTransferArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (origin indices : CheckM Unit) (rest : Option (CheckError → CheckM Unit)) :
    Agrees (passTransferArg prog fit callee prm p origin indices rest)
      (passTransferArg prog fit callee prm p origin indices none) := by
  unfold passTransferArg
  dsimp only
  agrees_steps

/-- An argument whose match waits succeeds as the same argument checked on
its own does. -/
theorem checkArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    (e : Expr) (rest : Option (CheckError → CheckM Unit)) :
    Agrees (checkArg prog fit callee prm load e rest) (checkArg prog fit callee prm load e) := by
  rw [checkArg.eq_def, checkArg.eq_def]
  split
  · exact Agrees.bind (Agrees.refl _) fun _ => deferMatch?_agrees _ _ _
  · exact deferMatch?_agrees _ _ _
  · exact passTransferArg_agrees _ _ _ _ _ _ _ _
  · exact passExprArg_agrees _ _ _ _ _ _ _ _ _ _

/-- The success of an argument whose match waits is the success of the same
argument checked on its own. -/
theorem checkArg_alone {prog : Program} {fit : Fit} {callee : Name} {prm : Param} {load : ArgLoad}
    {e : Expr} {rest : Option (CheckError → CheckM Unit)} {s : State} {v : (List Place × Nat) × State}
    (ok : (checkArg prog fit callee prm load e rest).run s = .ok v) :
    (checkArg prog fit callee prm load e).run s = .ok v :=
  (checkArg_agrees prog fit callee prm load e rest s v).mp ok

end MojoGrimoire.Check
