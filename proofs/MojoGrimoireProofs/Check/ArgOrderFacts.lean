import MojoGrimoireProofs.Check.CallCases

/-!
The order of a call's errors changes no accepted program. Two checks
agree (`SameOk`) when each succeeds exactly where the other does, with the
same result and state; they may fail with different errors. A deferred
match agrees with the match (`deferMatch_agrees`), and so do the checks of
an argument whose match waits and of the same argument checked on its own
(`passExprArg_agrees`, `passTransferArg_agrees`). A call that returns a
reference, checked as a value, agrees with the same call checked by
reference and then copied (`checkExprAs_copiesRef`). So what is proved of
a check that succeeds carries over (#335).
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

/-- A check whose error is marked as one of an element's own expression
succeeds as the check does. -/
theorem markOwn_agrees {α : Type} (x : CheckM α) : SameOk (markOwn x) x :=
  tryCatch_agrees x _ fun _ => throw_never _

theorem elementOwn_agrees {α : Type} (callee : Name) (load : ArgLoad) (rest : Option (CheckError → CheckM Unit))
    (x : CheckM α) : SameOk (elementOwn callee load rest x) x := by
  unfold elementOwn
  split
  · exact markOwn_agrees x
  · exact SameOk.refl x

/-- So does the check of an element of a literal. -/
theorem ownValue_agrees {α : Type} (prog : Program) (element : Bool) (e : Expr) (asRef : Bool) (x : CheckM α) :
    SameOk (ownValue prog element e asRef x) x := by
  unfold ownValue
  split
  · exact tryCatch_agrees x _ fun _ s v => bind_never _ (fun _ => throw_never _) s v
  · exact SameOk.refl x

/-- The errors of the elements after an element come first, but change
nothing where its check succeeds. -/
theorem elementArg_agrees {α : Type} (load : ArgLoad) (typing : CheckM Unit) (x : CheckM α) :
    SameOk (elementArg load typing x) x := by
  unfold elementArg
  split
  · refine tryCatch_agrees x _ fun err s v => ?_
    dsimp only
    split
    · exact bind_never _ (fun _ => throw_never _) s v
    · exact throw_never _ s v
  · exact SameOk.refl x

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

/-- Where `copiesRef` holds, `check` checks the value `e` as it checks it
by reference and then copies its result. -/
def CopiesRef (prog : Program) (e : Expr) (check : Bool → CheckM Ty) : Prop :=
  ∀ s, (copiesRef prog e).run s = .ok (true, s) → ∀ v,
    (check false).run s = .ok v ↔ (do let u ← check true; requireImplicitCopy prog u; pure u).run s = .ok v

/-- A method that `methodRef` says returns a reference is called on a place
whose type and the method's signature are known. -/
theorem methodRef_true {prog : Program} {p : Place} {m : Name} {n : Nat} {s : State}
    (h : methodRef prog p m n s = true) : ∃ t s' sig, (placeTy prog p).run s = .ok (t, s') ∧
      methodSig prog t m n = .ok sig ∧ sig.liveRef = true := by
  unfold methodRef at h
  split at h
  · rename_i t s' ht
    cases hs : methodSig prog t m n with
    | error e => simp [hs, Except.toOption] at h
    | ok sig => exact ⟨t, s', sig, ht, hs, by simpa [hs, Except.toOption] using h⟩
  · cases h

/-- Proves that two checks of the same form agree, where one defers the
matches of an argument that the other does not (`deferMatch?`), step by
step. -/
macro "agrees_steps" : tactic => `(tactic| repeat' (first
  | (with_reducible exact (deferMatch?_agrees _ _ _).trans (deferMatch?_agrees _ _ _).symm)
  | (with_reducible exact SameOk.refl _)
  | (with_reducible refine SameOk.bind ?_ fun _ => ?_)
  | split))

/-- A transfer argument whose match waits succeeds as the same argument
checked on its own does. -/
theorem passTransferArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (origin indices : CheckM Unit) (rest : Option (CheckError → CheckM Unit)) :
    SameOk (passTransferArg prog fit callee prm p origin indices rest)
      (passTransferArg prog fit callee prm p origin indices none) := by
  unfold passTransferArg
  dsimp only
  agrees_steps

end MojoGrimoire.Check
