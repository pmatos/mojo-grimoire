import MojoGrimoire.Check.CallCases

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

/-- Where `copiesRef` holds, `check` checks the value `e` as it checks it
by reference and then copies its result. -/
def CopiesRef (prog : Program) (e : Expr) (check : Bool → CheckM Ty) : Prop :=
  ∀ s, (copiesRef prog e).run s = .ok (true, s) → ∀ v,
    (check false).run s = .ok v ↔ (do let u ← check true; requireImplicitCopy prog u; pure u).run s = .ok v

/-- A method that `methodRef` says returns a reference is called on a place
that holds no index, whose type and the method's signature are known. -/
theorem methodRef_true {prog : Program} {p : Place} {m : Name} {n : Nat} {s : State}
    (h : methodRef prog p m n s = true) : unindexed p = true ∧ ∃ t s' sig, (placeTy prog p).run s = .ok (t, s') ∧
      methodSig prog t m n = .ok sig ∧ sig.liveRef = true := by
  unfold methodRef at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i t s' ht
    cases hs : methodSig prog t m n with
    | error e => simp [hs, Except.toOption] at h2
    | ok sig => exact ⟨t, s', sig, ht, hs, by simpa [hs, Except.toOption] using h2⟩
  · cases h2

theorem throughGetter_unindexed (prog : Program) : ∀ {q : Place}, unindexed q = true →
    throughGetter prog q = pure false
  | .var _, _ => rfl
  | .field q _, h => by simp only [throughGetter]; exact throughGetter_unindexed prog (q := q) h

theorem indicesOf_unindexed (prog : Program) (b : Bool) : ∀ {q : Place}, unindexed q = true →
    indicesOf prog b q = pure ()
  | .var x, _ => indicesOf_atVar prog b x
  | .field q f, h => by rw [indicesOf_atField]; exact indicesOf_unindexed prog b (q := q) h

/-- A place that holds no index has no index to check. -/
theorem checkIndices_unindexed (prog : Program) {p : Place} (h : unindexed p = true) :
    checkIndices prog p = pure () := by
  rw [checkIndices_eq, throughGetter_unindexed prog h]
  simp only [pure_bind]
  exact indicesOf_unindexed prog _ h

/-- Calling a method that returns a reference for its value is calling it
by reference and then copying its result. -/
theorem methodCall_false (prog : Program) (p : Place) (t : Ty) (m : Name) (args : List Expr)
    (sig : Signature) (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat)))
    (live : sig.liveRef = true) :
    methodCall prog false p t m args sig typing check =
      (do let r ← methodCall prog true p t m args sig typing check; requireImplicitCopy prog r; pure r) := by
  obtain ⟨origin, owned⟩ := Signature.liveRef_parts live
  unfold methodCall refResult
  have tb : ∀ {α β : Type} (e : CheckError) (f : α → CheckM β), (throw e : CheckM α) >>= f = throw e :=
    fun _ _ => rfl
  have ib : ∀ {α β : Type} {c : Prop} [Decidable c] (a b : CheckM α) (k : α → CheckM β),
      (if c then a else b) >>= k = if c then a >>= k else b >>= k := by
    intros; split <;> rfl
  rw [bind_assoc]
  refine congrArg (fun k => (get : CheckM State) >>= k) (funext fun st => ?_)
  cases h1 : structMisfit prog st.resolved t m <;> cases h2 : sig.self <;>
    simp only [origin, owned, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true,
      Bool.false_and, ↓reduceIte, bind_assoc, pure_bind, tb]
  rename_i self
  cases h3 : consumedReceiver self.conv p <;> cases h4 : passedByValue prog self <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ib]

/-- A call that `copiesRef` says returns a reference is checked as a value
as it is checked by reference and then copied. -/
theorem checkExprAs_copiesRef (prog : Program) (e : Expr) (late : Bool) (target : Option Place) (arg : Bool) :
    CopiesRef prog e (fun r => checkExprAs prog r e late target arg) := by
  intro s h v
  dsimp only
  match e with
  | .call f args =>
    have hb : (callSig prog f).toOption.any Signature.liveRef = true := (Prod.mk.inj (Except.ok.inj h)).1
    cases hs : callSig prog f with
    | error err => simp [hs, Except.toOption] at hb
    | ok sig =>
      have live : sig.liveRef = true := by simpa [hs, Except.toOption] using hb
      obtain ⟨origin, owned⟩ := Signature.liveRef_parts live
      suffices same : checkExprAs prog false (.call f args) late target arg =
          (do let u ← checkExprAs prog true (.call f args) late target arg; requireImplicitCopy prog u; pure u) by
        rw [same]
      rw [checkExprAs_call, checkExprAs_call]
      have ib : ∀ {α β : Type} {c : Prop} [Decidable c] (a b : CheckM α) (k : α → CheckM β),
          (if c then a else b) >>= k = if c then a >>= k else b >>= k := by
        intros; split <;> rfl
      rcases args with _ | ⟨a, rest⟩
      · simp only [hs, finishCall_eq, refResult, origin, owned, Bool.false_and, Bool.not_false, Bool.not_true, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ib]
      · cases a <;> simp only [hs, finishCall_eq, refResult, origin, owned, Bool.false_and, Bool.not_false, Bool.not_true, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ib]
  | .method p m args =>
    have hb : methodRef prog p m args.length s = true := (Prod.mk.inj (Except.ok.inj h)).1
    obtain ⟨hp, t, s1, sig, ht, hsig, live⟩ := methodRef_true hb
    rw [checkExprAs, checkExprAs, checkIndices_unindexed prog hp]
    simp only [pure_bind, bind_assoc]
    rw [run_bind_ok ht, run_bind_ok ht]
    simp only [listInitElem_of_liveRef hsig live]
    simp only [calledMethodSig, hsig, pure_bind, methodCall_false prog p t m args sig _ _ live, bind_assoc]
    refine (SameOk.bind (SameOk.refl _) fun r => ?_) s1 v
    cases t <;> simp only [pure_bind, bind_assoc] <;>
      first | exact SameOk.refl _ | exact copy_commutes prog r _ (instCall_keeps prog _)
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .list ..
  | .listInit .. | .withDrops .. | .temp .. => cases (Prod.mk.inj (Except.ok.inj h)).1

/-- Checking an argument's value with its match deferred succeeds as
`resultCopyLast` does, when a call that `copiesRef` says returns a
reference is checked as a value as by reference and then copied. -/
theorem resultArg_agrees (prog : Program) (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty)
    (retry : CheckM Bool) (rest : CheckError → CheckM Unit) (copies : CopiesRef prog e check) :
    SameOk (resultArg prog e fit t check retry rest) (resultCopyLast e fit t check retry) := by
  have last : SameOk (check false >>= fun u => expectArg fit t u) (resultCopyLast e fit t check retry) := by
    unfold resultCopyLast
    exact (SameOk.bind (tryCatch_agrees _ _ fun err s v => resultCopyLast_handler_fails e fit t check retry err s v)
      fun _ => SameOk.refl _).symm
  intro s v
  obtain ⟨b, hb⟩ : ∃ b, (copiesRef prog e).run s = .ok (b, s) := ⟨_, rfl⟩
  unfold resultArg
  rw [run_bind_ok hb]
  cases b with
  | false =>
    refine ((SameOk.bind (tryCatch_agrees _ _ fun _ s v => bind_never _ (fun _ => throw_never _) s v)
      fun u => deferMatch_agrees _ _).trans last) s v
  | true =>
    have waits : SameOk
        (do
          let u ← check true
          deferMatch rest (expectArg fit t u)
          deferMatch rest (requireImplicitCopy prog u))
        (do
          let u ← check true
          requireImplicitCopy prog u
          expectArg fit t u) :=
      SameOk.bind (SameOk.refl _) fun u =>
        (SameOk.bind (deferMatch_agrees _ _) fun _ => deferMatch_agrees _ _).trans (expect_commutes prog fit t u).symm
    refine (waits s v).trans (Iff.trans ?_ (last s v))
    have assoc : (do let u ← check true; requireImplicitCopy prog u; expectArg fit t u) =
        ((do let u ← check true; requireImplicitCopy prog u; pure u) >>= fun u => expectArg fit t u) := by
      simp only [bind_assoc, pure_bind]
    rw [assoc]
    exact (bind_at (copies s hb) _ v).symm

theorem valueArg_agrees (prog : Program) (rest : Option (CheckError → CheckM Unit)) (e : Expr) (fit : Fit)
    (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) (copies : CopiesRef prog e check) :
    SameOk (valueArg prog rest e fit t check retry) (resultCopyLast e fit t check retry) := by
  cases rest with
  | none => exact SameOk.refl _
  | some r => exact resultArg_agrees prog e fit t check retry r copies

/-- Proves that two checks of the same form agree, where one defers the
matches of an argument that the other does not (`deferMatch?`), step by
step. -/
macro "agrees_steps" : tactic => `(tactic| repeat' (first
  | (with_reducible exact (deferMatch?_agrees _ _ _).trans (deferMatch?_agrees _ _ _).symm)
  | (with_reducible exact SameOk.refl _)
  | (with_reducible refine SameOk.bind ?_ fun _ => ?_)
  | split))

/-- A value argument whose match waits succeeds as the same argument
checked on its own does. -/
theorem passExprArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer typing typing' : CheckM Unit)
    (rest : Option (CheckError → CheckM Unit))
    (copies : CopiesRef prog e check) :
    SameOk (passExprArg prog fit callee prm e check mutableTransfer typing rest)
      (passExprArg prog fit callee prm e check mutableTransfer typing' none) := by
  unfold passExprArg
  dsimp only
  agrees_steps
  all_goals exact (valueArg_agrees _ _ _ _ _ _ _ copies).trans (valueArg_agrees _ _ _ _ _ _ _ copies).symm

/-- A transfer argument whose match waits succeeds as the same argument
checked on its own does. -/
theorem passTransferArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (origin indices : CheckM Unit) (rest : Option (CheckError → CheckM Unit)) :
    SameOk (passTransferArg prog fit callee prm p origin indices rest)
      (passTransferArg prog fit callee prm p origin indices none) := by
  unfold passTransferArg
  dsimp only
  agrees_steps

/-- An argument whose match waits succeeds as the same argument checked on
its own does. -/
theorem checkArg_agrees (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    (e : Expr) (rest : Option (CheckError → CheckM Unit)) :
    SameOk (checkArg prog fit callee prm load e rest) (checkArg prog fit callee prm load e) := by
  rw [checkArg.eq_def, checkArg.eq_def]
  split
  · exact SameOk.bind (SameOk.refl _) fun _ => deferMatch?_agrees _ _ _
  · exact (deferList?_agrees _ _ _ _).trans (deferList?_agrees _ _ _ _).symm
  · exact passTransferArg_agrees _ _ _ _ _ _ _ _
  · exact passExprArg_agrees _ _ _ _ _ _ _ _ _ _ (checkExprAs_copiesRef _ _ _ _ _)

/-- The success of an argument whose match waits is the success of the same
argument checked on its own. -/
theorem checkArg_alone {prog : Program} {fit : Fit} {callee : Name} {prm : Param} {load : ArgLoad}
    {e : Expr} {rest : Option (CheckError → CheckM Unit)} {s : State} {v : (List Place × Nat) × State}
    (ok : (checkArg prog fit callee prm load e rest).run s = .ok v) :
    (checkArg prog fit callee prm load e).run s = .ok v :=
  (checkArg_agrees prog fit callee prm load e rest s v).mp ok

end MojoGrimoire.Check
