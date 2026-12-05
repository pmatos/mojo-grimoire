import MojoGrimoire.Check.ElaborationValidation
import MojoGrimoire.Check.ElaborationPassBody
import MojoGrimoire.Check.ElaborationSwapBase
import MojoGrimoire.Check.ElaborationFold
import MojoGrimoire.Check.ElaborationIndex

/-!
The folded-condition pass and the strict index pass check the same bodies
as the ordinary type and flow passes. Each body check runs its signature,
its origin and then one core action (`bodyCore`) from a start state that
records the phase, the strict-index flag and the folding flag. The
signature and origin checks are the same on the two programs for every
lowered body, so the whole recheck reduces to one obligation per body
core, in each mode the source selects (`checkElaborated_of_cores`): the
folded pass is the type pass's obligation with the folding flag set, and
the strict tiers are the type and flow obligations with the strict flag set.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation PassBodyPreservation SwapPreservation

/-- The part of a body check that runs after its signature and origin: the
block, then the missing return or the exit checks. -/
def bodyCore (p : Program) (fd : FunDecl) : CheckM (Option CheckError) := do
  checkBlock p fd fd.body
  if !(← get).live then return none
  if fd.result != Ty.noneType then return some (CheckError.missingReturn fd.name)
  checkExit p
  return none

theorem checkBody_core (p : Program) (strict : Bool) (ph : Phase) (st : Stage) (fd : FunDecl)
    (folds : Bool) (owner : Option (Option Name)) :
    checkBody p strict ph st fd folds owner = (do
      checkSignature p fd
      checkOrigin p fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, fd.name))
      let (m, s) ← (bodyCore p fd).run (initial fd strict ph st folds)
      pure (m, s.events)) := rfl

/-- The body core of the explicit body accepts, with the same missing
return, whenever the source body core does, from the start state of the
given phase and flags. This is what the statement-level preservation of
#38 (steps 1 to 4) supplies at a body's entry. -/
def CoreKeeps (p : Program) (strict : Bool) (ph : Phase) (folds : Bool) (a b : FunDecl) : Prop :=
  ∀ m t, (bodyCore p a).run (initial a strict ph .ends folds) = .ok (m, t) →
    ∃ u, (bodyCore (elabProgram p) b).run (initial b strict ph .ends folds) = .ok (m, u)

/-- `CoreKeeps` at every lowered body of the program. -/
def Keeps (p : Program) (strict : Bool) (ph : Phase) (folds : Bool) : Prop :=
  ∀ a b, LoweredBody p a b → CoreKeeps p strict ph folds a b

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

theorem signature_lowered (p : Program) {a b : FunDecl} (h : SameSig a b) :
    checkSignature (elabProgram p) b = checkSignature p a := by
  simp only [checkSignature, h.params, h.result, validTy_eq]

theorem origin_lowered (p : Program) {a b : FunDecl} (h : SameSig a b) (t : Thunk Bool) :
    checkOrigin (elabProgram p) b t = checkOrigin p a t := by
  simp only [checkOrigin, h.origin, h.params, h.name, h.result, byValueIn_eq]

/-- An origin check that accepts keeps accepting when fewer declarations are
known to resolve before it. -/
theorem origin_weaker (prog : Program) (fd : FunDecl) (t u : Thunk Bool) (le : u.get = true → t.get = true)
    (ok : checkOrigin prog fd t = .ok ()) : checkOrigin prog fd u = .ok () := by
  let step (v : Thunk Bool) (o : Name) : Except CheckError Param := do
    let some prm := fd.params.find? (·.name == o) | throw (.invalidOrigin fd.name)
    if prm.conv == .read && byValueIn prog prm.ty && v.get then throw (.escapingReference fd.name)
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
            intro hc; simp [hc] at h; cases h
          cases ht : t.get <;> simp_all
        · simp [c, le hu] at h; cases h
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
  cases horig : fd.origin with
  | none => rfl
  | some os =>
    simp only [horig] at ok ⊢
    change (do let prms ← os.mapM (step t); _) = _ at ok
    change (do let prms ← os.mapM (step u); _) = _
    cases hm : os.mapM (step t) with
    | error e => simp [hm, bind, Except.bind] at ok
    | ok prms =>
      rw [all os prms hm]
      simpa [hm, bind, Except.bind] using ok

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

/-- A body check carries its acceptance and missing return to the lowered
body when its core does, and resolution before its origin is kept or not
asked for. -/
theorem body_keeps (p : Program) {a b : FunDecl} (pair : LoweredBody p a b) (strict : Bool) (ph : Phase)
    (folds : Bool) (owner : Option (Option Name)) (resolution : owner = none ∨ ResolutionKept p)
    (core : CoreKeeps p strict ph folds a b) (r : Option CheckError) (ev : List InstEvent)
    (ok : checkBody p strict ph .ends a folds owner = .ok (r, ev)) :
    ∃ ev', checkBody (elabProgram p) strict ph .ends b folds owner = .ok (r, ev') := by
  have h := pair.sig
  rw [checkBody_core] at ok ⊢
  rw [signature_lowered p h, origin_lowered p h]
  cases hs : checkSignature p a with
  | error e => simp [hs, bind, Except.bind] at ok
  | ok _ =>
    simp only [hs, bind, Except.bind] at ok ⊢
    cases ho : checkOrigin p a (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, a.name)) with
    | error e => simp [ho] at ok
    | ok _ =>
      rw [origin_weaker p a _ _ (thunk_weaker p h owner resolution) ho]
      simp only [ho] at ok ⊢
      cases hc : (bodyCore p a).run (initial a strict ph .ends folds) with
      | error e => simp [hc] at ok
      | ok mt =>
        obtain ⟨m, t⟩ := mt
        obtain ⟨u, hu⟩ := core m t hc
        simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨u.events, by simp [hu, pure, Except.pure]⟩

/-- The folded pass's obligation at each lowered body follows from the type
pass's core obligation with the folding flag set. -/
theorem folded_of_cores (p : Program) (keeps : Keeps p false .type true) (a b : FunDecl) (pair : LoweredBody p a b)
    (ok : Accepts (checkBody p false .type .ends a true)) : Accepts (checkBody (elabProgram p) false .type .ends b true) := by
  obtain ⟨⟨r, ev⟩, h⟩ := ok
  obtain ⟨ev', h'⟩ := body_keeps p pair false .type true none (.inl rfl) (keeps a b pair) r ev h
  exact ⟨_, h'⟩

/-- The verdict of a phase at the end stage carries over, with its missing
return. -/
abbrev PhaseResults (ph : Phase) (old new : BodyCheck) := Checks (old ph .ends) (new ph .ends)

theorem prefix_checks (c : Except CheckError Unit) {x y : Except CheckError BodyResult} (h : Checks x y) :
    Checks (c >>= fun _ => x) (c >>= fun _ => y) := by
  intro r ev ok
  cases hc : c with
  | error e => simp [hc, bind, Except.bind] at ok
  | ok _ => simp only [hc, bind, Except.bind] at ok ⊢; exact h r ev ok

theorem body_checks (p : Program) {a b : FunDecl} (pair : LoweredBody p a b) (strict : Bool) (ph : Phase)
    (owner : Option (Option Name)) (resolution : ResolutionKept p) (core : CoreKeeps p strict ph false a b) :
    Checks (checkBody p strict ph .ends a false owner) (checkBody (elabProgram p) strict ph .ends b false owner) :=
  fun r ev ok => body_keeps p pair strict ph false owner (.inr resolution) core r ev ok

/-- Every selected declaration of the two programs carries the verdict of a
phase when each body core does. -/
theorem phase_bodies (p : Program) (strict : Bool) (ph : Phase) (keeps : Keeps p strict ph false)
    (resolution : ResolutionKept p) : Bodies p strict (PhaseResults ph) where
  funs i fd has := prefix_checks (checkConventions fd.name fd.params)
    (body_checks p (.function i fd has) strict ph _ resolution (keeps _ _ (.function i fd has)))
  inits i sd has fd mem := prefix_checks (checkInitShape sd.name fd)
    (body_checks p (.init i sd has fd mem) strict ph _ resolution (keeps _ _ (.init i sd has fd mem)))
  methods i sd has j fd mem := by
    have pair : LoweredBody p fd (elabFun p fd) := .method i sd has j fd mem
    have h := body_checks p pair strict ph (some (some sd.name)) resolution (keeps _ _ pair)
    change Checks (checkMethod p strict ph .ends sd.name fd) (checkMethod (elabProgram p) strict ph .ends sd.name (elabFun p fd))
    have op : operatorMisfit (elabFun p fd) = operatorMisfit fd := rfl
    have shape : checkMethodShape sd.name (elabFun p fd) = checkMethodShape sd.name fd := rfl
    simp only [checkMethod, op, shape]
    cases operatorMisfit fd with
    | some err => intro r ev ok; simp [bind, Except.bind] at ok
    | none => exact prefix_checks _ h
  deinits i sd has body mem := body_checks p (.deinit i sd has body mem) strict ph none resolution (keeps _ _ (.deinit i sd has body mem))

theorem type_bodies (p : Program) (strict : Bool) (keeps : Keeps p strict .type false)
    (resolution : ResolutionKept p) : Bodies p strict TypeResults :=
  phase_bodies p strict .type keeps resolution

theorem flow_bodies (p : Program) (strict : Bool) (keeps : Keeps p strict .flow false)
    (resolution : ResolutionKept p) : Bodies p strict FlowResults := by
  have h := phase_bodies p strict .flow keeps resolution
  have carry (a b : BodyCheck) (c : PhaseResults .flow a b) : FlowResults a b := by
    rintro ⟨⟨r, ev⟩, ok⟩
    obtain ⟨ev', h'⟩ := c r ev ok
    exact ⟨_, h'⟩
  exact ⟨fun i fd has => carry _ _ (h.funs i fd has), fun i sd has fd mem => carry _ _ (h.inits i sd has fd mem),
    fun i sd has j fd mem => carry _ _ (h.methods i sd has j fd mem),
    fun i sd has b mem => carry _ _ (h.deinits i sd has b mem)⟩

/-- Direct acceptance of the explicit program from one obligation per body
core: the type and flow passes in each index mode that the source selects,
and the type pass with the folding flag set when the source folds. The
folded pass and the strict tiers need nothing beyond these, and instantiation
needs nothing at all (`checkInstBodies_elaborateSource`). Each obligation is
about the one accepted source `s`, so its proof may use `accepted`. -/
theorem checkElaborated_of_cores (s : SourceProgram)
    (types : ∀ strict, (strict = true → indexedCalls s.core = true) → Keeps s.core strict .type false)
    (flow : ∀ strict, (strict = true → indexedCalls s.core = true) → Keeps s.core strict .flow false)
    (folded : programFolds s.core = true → Keeps s.core false .type true)
    (resolution : ResolutionKept s.core) (accepted : checkProgram s.core = .ok ()) :
    checkElaborated (elaborateSource s) = .ok () :=
  checkElaborated_of_bodies s (programFolds_elabProgram _) (indexedCalls_elabProgram _)
    (fun strict en => type_bodies _ strict (types strict en) resolution)
    (fun strict en => flow_bodies _ strict (flow strict en) resolution)
    (fun f a b pair ok => folded_of_cores _ (folded f) a b pair ok) accepted

end MojoGrimoire.Check.ValidationPreservation
