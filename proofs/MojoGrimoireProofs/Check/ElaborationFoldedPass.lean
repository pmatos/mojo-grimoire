import MojoGrimoireProofs.Check.ElaborationValidation
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationSwapBase
import MojoGrimoireProofs.Check.EnvCases

/-!
Every body check is a signature check, an origin check and one core action
(`bodyCore`) from a start state of its phase and flags. The type and flow
passes run it, behind the convention and shape checks, with an owner for
free functions and methods, and the strict index pass reruns them with the
strict flag set. The signature and the origin checks agree on every lowered
body, the origin check once resolution before it is kept
(`ResolutionKept`). So the recheck of an accepted source reduces to one
obligation per body core and mode.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation PassBodyPreservation SwapPreservation

/-- The part of a body check that runs after its signature and origin: the
block, then a `break` or `continue` outside a loop, the missing return or
the exit checks. -/
def bodyCore (p : Program) (fd : FunDecl) : CheckM (Option CheckError) := do
  checkBlock p fd fd.body
  if let some k := exitOutside fd.body then return some (CheckError.notInLoop k.keyword)
  if !(← get).live then return none
  if fd.result != Ty.noneType || fd.origin.isSome then return some (CheckError.missingReturn fd.name)
  checkExit p
  return none

/-- The second result accepts whenever the first does, with the same missing
return when `exact` holds. Only the type pass reads the missing return. -/
def Carried (exact : Bool) (x y : Except CheckError BodyResult) : Prop :=
  ∀ r ev, x = .ok (r, ev) → ∃ r' ev', y = .ok (r', ev') ∧ (exact = true → r' = r)

theorem Carried.accepts {exact : Bool} {x y : Except CheckError BodyResult} (h : Carried exact x y)
    (ok : Accepts x) : Accepts y := by
  obtain ⟨⟨r, ev⟩, hx⟩ := ok
  obtain ⟨r', ev', hy, _⟩ := h r ev hx
  exact ⟨_, hy⟩

theorem Carried.checks {x y : Except CheckError BodyResult} (h : Carried true x y) : Checks x y := by
  intro r ev ok
  obtain ⟨r', ev', hy, same⟩ := h r ev ok
  exact ⟨ev', by rw [hy, same rfl]⟩

theorem prefix_carried {exact : Bool} (c : Except CheckError Unit) {x y : Except CheckError BodyResult}
    (h : Carried exact x y) : Carried exact (c >>= fun _ => x) (c >>= fun _ => y) := by
  intro r ev ok
  cases hc : c with
  | error e => simp [hc, bind, Except.bind] at ok
  | ok _ => simp only [hc, bind, Except.bind] at ok ⊢; exact h r ev ok

/-- Resolution before an origin accepts on the explicit program only when it
accepts on the source. -/
def ResolutionKept (p : Program) : Prop :=
  ∀ f, resolvesBefore (elabProgram p) f = true → resolvesBefore p f = true

/-- A lowered body keeps its declaration: only its statements change. -/
structure SameSig (a b : FunDecl) : Prop where
  name : b.name = a.name
  params : b.params = a.params
  result : b.result = a.result
  origin : b.origin = a.origin

theorem LoweredBody.sig {p : Program} {a b : FunDecl} (pair : LoweredBody p a b) : SameSig a b := by
  cases pair <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The test of register-passable origins that accepts keeps
accepting when its resolution test holds less often. -/
theorem registerOrigins_weaker (prog : Program) (key : Name) (fd : FunDecl) (t u : Thunk Bool)
    (le : u.get = true → t.get = true) (os : List Name)
    (ok : registerOrigins prog key fd t os = .ok ()) : registerOrigins prog key fd u os = .ok () := by
  unfold registerOrigins at ok ⊢
  cases hu : u.get
  · cases present : partsPresent prog fd with
    | error e => simp [present, bind, Except.bind] at ok
    | ok _ => simp [bind, Except.bind]; rfl
  · simp only [le hu] at ok ⊢
    exact ok

/-- What accepts ran a first step that accepts. -/
theorem except_ok_bind {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} (h : (x >>= next) = .ok b) :
    ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Nothing is accepted once a part that is missing, or the error after it, is thrown. -/
theorem partsPresent_throw (prog : Program) (fd : FunDecl) (e : CheckError) {α : Type} (a : α) :
    (partsPresent prog fd *> throw e : Except CheckError α) ≠ .ok a := by
  cases h : partsPresent prog fd <;> simp [SeqRight.seqRight, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- An origin check that accepts keeps accepting when its resolution test
holds less often. -/
theorem origin_weaker (prog : Program) (fd : FunDecl) (t u : Thunk Bool) (le : u.get = true → t.get = true)
    (key : Name) (ok : checkOrigin prog fd t key = .ok ()) : checkOrigin prog fd u key = .ok () := by
  let step (v : Thunk Bool) (o : Name) : Except CheckError Param := do
    let some prm := fd.params.find? (·.name == o) | throw (originNameError prog fd o)
    if prm.conv == .read && byValueIn prog prm.ty && v.get then partsPresent prog fd *> throw (.escapingReference fd.name)
    pure prm
  have each (o : Name) (prm : Param) (h : step t o = .ok prm) : step u o = .ok prm := by
    simp only [step] at h ⊢
    cases hf : fd.params.find? (·.name == o) with
    | none => simp [hf] at h
    | some q =>
      simp only [hf] at h ⊢
      by_cases c : (q.conv == Conv.read && byValueIn prog q.ty) = true
      · cases hu : u.get
        · have : (q.conv == Conv.read && byValueIn prog q.ty && t.get) = true → False := by
            intro hc
            simp only [hc, ite_true] at h
            obtain ⟨_, thrown, _⟩ := except_ok_bind h
            exact partsPresent_throw _ _ _ _ thrown
          cases ht : t.get <;> simp_all
        · simp only [c, le hu, Bool.and_self, ite_true] at h
          obtain ⟨_, thrown, _⟩ := except_ok_bind h
          exact absurd thrown (partsPresent_throw _ _ _ _)
      · simp only [Bool.not_eq_true] at c
        simp_all
  have all (os : List Name) (prms : List Param) (h : os.mapM (step t) = .ok prms) : os.mapM (step u) = .ok prms := by
    induction os generalizing prms with
    | nil => simpa using h
    | cons o rest ih =>
      simp only [List.mapM_cons, bind, Except.bind] at h ⊢
      cases ho : step t o with
      | error e => simp [ho] at h
      | ok prm =>
        rw [each o prm ho]
        simp only [ho] at h
        cases hr : rest.mapM (step t) with
        | error e => simp [hr] at h
        | ok rs => simp_all
  unfold checkOrigin at ok ⊢
  dsimp only at ok ⊢
  generalize (if List.isEmpty _ = true then _ else _) = names at ok ⊢
  cases names with
  | none => rfl
  | some os =>
    dsimp only at ok ⊢
    change (do let prms ← os.mapM (step t); _) = _ at ok
    change (do let prms ← os.mapM (step u); _) = _
    cases hm : os.mapM (step t) with
    | error e => simp [hm, bind, Except.bind] at ok
    | ok prms =>
      rw [all os prms hm]
      simp only [hm, bind, Except.bind] at ok ⊢
      cases hv : registerOrigins prog key fd t os with
      | error e => simp [hv] at ok
      | ok x =>
        rw [registerOrigins_weaker prog key fd t u le os (by cases x; exact hv)]
        simpa [hv] using ok

/-- The names of an origin that are accepted stay accepted when the test
of a `read` parameter used by value holds less often. -/
theorem originNames_weaker (prog : Program) (fd : FunDecl) (t u : Thunk Bool)
    (le : u.get = true → t.get = true) :
    (os : List Name) → originNames prog fd t os = .ok () → originNames prog fd u os = .ok ()
  | [], _ => rfl
  | o :: os, ok => by
    unfold originNames at ok ⊢
    by_cases untracked : untrackedResults.contains o = true
    · simp only [untracked, ite_true] at ok ⊢
      exact originNames_weaker prog fd t u le os ok
    simp only [untracked] at ok ⊢
    cases hf : fd.params.find? (·.name == o) with
    | none => simp [hf] at ok
    | some q =>
      simp only [hf] at ok ⊢
      by_cases c : (q.conv == Conv.read && byValueIn prog q.ty) = true
      · cases hu : u.get
        · have rest : originNames prog fd t os = .ok () := by
            cases ht : t.get
            · simpa [ht] using ok
            · simp only [c, ht, Bool.and_self, ite_true] at ok
              cases h : partsPresent prog fd <;> simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
          simpa [c, hu] using originNames_weaker prog fd t u le os rest
        · cases h : partsPresent prog fd <;>
            simp [c, le hu, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [Bool.not_eq_true] at c
        simp only [c, Bool.false_and, Bool.false_eq_true, ite_false] at ok ⊢
        simpa using originNames_weaker prog fd t u le os (by simpa using ok)

theorem thunk_weaker (p : Program) {a b : FunDecl} (h : SameSig a b) (owner : Option (Option Name))
    (resolution : owner = none ∨ ResolutionKept p) :
    (Thunk.mk fun _ => owner.any fun s => resolvesBefore (elabProgram p) (s, b.name)).get = true →
      (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, a.name)).get = true := by
  intro hb
  simp only [Thunk.get] at hb ⊢
  rcases resolution with none | kept
  · subst none; simp at hb
  · cases owner with
    | none => simp at hb
    | some o => rw [h.name] at hb; simpa using kept _ (by simpa using hb)

end MojoGrimoire.Check.ValidationPreservation
