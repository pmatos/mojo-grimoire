import MojoGrimoire.Check.ElaborationValidation
import MojoGrimoire.Check.ElaborationPassBody
import MojoGrimoire.Check.ElaborationSwapBase
import MojoGrimoire.Check.ElaborationFold
import MojoGrimoire.Check.EnvCases

/-!
Every body check is a signature check, an origin check and one core action
(`bodyCore`) from a start state of its phase and flags. The type and flow
passes run it, behind the convention and shape checks, with an owner for
free functions and methods. The folded-condition pass runs the bare body
check with the folding flag set and no owner, and the strict index pass
reruns the type and flow passes with the strict flag set. The signature and
the origin checks agree on every lowered body, the origin check once
resolution before it is kept (`ResolutionKept`). So the recheck of an
accepted source reduces to one obligation per body core and mode, and the
folded and strict tiers are those obligations at other flags
(`checkElaborated_of_cores`).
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

theorem checkBody_core (p : Program) (strict : Bool) (ph : Phase) (st : Stage) (fd : FunDecl)
    (folds : Bool) (owner : Option (Option Name)) (resolved : List Name) :
    checkBody p strict ph st fd folds owner resolved = (do
      checkSignature p fd
      checkOrigin p fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, fd.name))
      let (m, s) ← (bodyCore p fd).run (initial fd strict ph st folds resolved)
      pure (m, s.events)) := rfl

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

/-- The explicit body core accepts whenever the source body core does, from
each body's start state of the given phase and flags and the structs
resolved in declaration order `resolved`, with the same missing return when
`exact` holds. This is what the statement-level preservation of #38 (steps
1 to 4) supplies at a body's entry. -/
def CoreKeeps (exact : Bool) (p : Program) (strict : Bool) (ph : Phase) (folds : Bool) (resolved : List Name)
    (a b : FunDecl) : Prop :=
  ∀ m t, (bodyCore p a).run (initial a strict ph .ends folds resolved) = .ok (m, t) →
    ∃ m' u, (bodyCore (elabProgram p) b).run (initial b strict ph .ends folds resolved) = .ok (m', u) ∧
      (exact = true → m' = m)

/-- `CoreKeeps` at every lowered body of the program, from the structs
that its declarations resolve in their order. -/
def Keeps (exact : Bool) (p : Program) (strict : Bool) (ph : Phase) (folds : Bool) : Prop :=
  ∀ a b, LoweredBody p a b → CoreKeeps exact p strict ph folds (resolvedInOrder p) a b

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
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [checkSignature, h.params, h.result, validTy_eq, typeError_names _ _ names]

theorem origin_lowered (p : Program) {a b : FunDecl} (h : SameSig a b) (t : Thunk Bool) :
    checkOrigin (elabProgram p) b t = checkOrigin p a t := by
  simp only [checkOrigin, ownedByValue, h.origin, h.params, h.name, byValueIn_eq]

/-- The test of a `var` parameter used by value that accepts keeps
accepting when its resolution test holds less often. -/
theorem ownedByValue_weaker (prog : Program) (fd : FunDecl) (t u : Thunk Bool)
    (le : u.get = true → t.get = true) (os : List Name)
    (ok : ownedByValue prog fd t os = .ok ()) : ownedByValue prog fd u os = .ok () := by
  unfold ownedByValue at ok ⊢
  cases hu : u.get
  · simp; rfl
  · simp only [le hu] at ok ⊢
    exact ok

/-- An origin check that accepts keeps accepting when its resolution test
holds less often. -/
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
      simp only [hm, bind, Except.bind] at ok ⊢
      cases hv : ownedByValue prog fd t os with
      | error e => simp [hv] at ok
      | ok x =>
        rw [ownedByValue_weaker prog fd t u le os (by cases x; exact hv)]
        simpa [hv] using ok

/-- The names of an origin that are accepted stay accepted when the test
of a `read` parameter used by value holds less often. -/
theorem originNames_weaker (prog : Program) (fd : FunDecl) (t u : Thunk Bool)
    (le : u.get = true → t.get = true) :
    (os : List Name) → originNames prog fd t os = .ok () → originNames prog fd u os = .ok ()
  | [], _ => rfl
  | o :: os, ok => by
    unfold originNames at ok ⊢
    cases hf : fd.params.find? (·.name == o) with
    | none => simp [hf] at ok
    | some q =>
      simp only [hf] at ok ⊢
      by_cases c : (q.conv == Conv.read && byValueIn prog q.ty) = true
      · cases hu : u.get
        · have rest : originNames prog fd t os = .ok () := by
            cases ht : t.get <;> simp_all [bind, Except.bind]
          simpa [c, hu] using originNames_weaker prog fd t u le os rest
        · simp [c, le hu, bind, Except.bind] at ok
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

/-- A body check carries its acceptance, and its missing return when
`exact` holds, to the lowered body when its core does, and resolution
before its origin is kept or not asked for. -/
theorem body_keeps {exact : Bool} (p : Program) {a b : FunDecl} (pair : LoweredBody p a b) (strict : Bool)
    (ph : Phase) (folds : Bool) (owner : Option (Option Name)) (resolution : owner = none ∨ ResolutionKept p)
    (core : CoreKeeps exact p strict ph folds (resolvedInOrder p) a b) :
    Carried exact (checkBody p strict ph .ends a folds owner) (checkBody (elabProgram p) strict ph .ends b folds owner) := by
  intro r ev ok
  have h := pair.sig
  rw [checkBody_core] at ok ⊢
  rw [resolvedInOrder_eq]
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
      cases hc : (bodyCore p a).run (initial a strict ph .ends folds (resolvedInOrder p)) with
      | error e => simp [hc] at ok
      | ok mt =>
        obtain ⟨m, t⟩ := mt
        obtain ⟨m', u, hu, same⟩ := core m t hc
        simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨m', u.events, by simp [hu, pure, Except.pure], same⟩

/-- Every selected declaration of the two programs carries the verdict of a
phase, in the relation `R` that the phase needs, when each body core does. -/
theorem phase_bodies {exact : Bool} (p : Program) (strict : Bool) (ph : Phase) (keeps : Keeps exact p strict ph false)
    (resolution : ResolutionKept p) (R : BodyCheck → BodyCheck → Prop)
    (carry : ∀ a b : BodyCheck, Carried exact (a ph .ends) (b ph .ends) → R a b) : Bodies p strict R where
  funs i fd has := carry _ _ (prefix_carried (checkFunctionName fd)
    (prefix_carried (checkConventions fd.name fd.params)
    (body_keeps p (.function i fd has) strict ph false _ (.inr resolution) (keeps _ _ (.function i fd has)))))
  inits i sd has fd mem := carry _ _ (prefix_carried (checkInitShape sd.name fd)
    (body_keeps p (.init i sd has fd mem) strict ph false _ (.inr resolution) (keeps _ _ (.init i sd has fd mem))))
  methods i sd has j fd mem := by
    have pair : LoweredBody p fd (elabFun p fd) := .method i sd has j fd mem
    have h := body_keeps p pair strict ph false (some (some sd.name)) (.inr resolution) (keeps _ _ pair)
    apply carry
    change Carried exact (checkMethod p strict ph .ends sd.name fd)
      (checkMethod (elabProgram p) strict ph .ends sd.name (elabFun p fd))
    intro r ev ok
    cases hm : methodSignature p sd.name fd (Thunk.mk fun _ => resolvesBefore p (some sd.name, fd.name)) with
    | error e => simp [checkMethod, hm, bind, Except.bind] at ok
    | ok token =>
      have kept : methodSignature (elabProgram p) sd.name (elabFun p fd)
          (Thunk.mk fun _ => resolvesBefore (elabProgram p) (some sd.name, (elabFun p fd).name)) = .ok () := by
        rw [methodSignature_eq]
        unfold methodSignature at hm ⊢
        cases hw : memberParams p sd.name fd.name true [] fd.params with
        | error e => simp [hw, bind, Except.bind] at hm
        | ok _ =>
          cases hs : checkSignature p fd with
          | error e => simp [hw, hs, bind, Except.bind] at hm
          | ok _ =>
            simp only [hw, hs, bind, Except.bind] at hm ⊢
            cases ho : originNames p fd (Thunk.mk fun _ => resolvesBefore p (some sd.name, fd.name))
                (fd.origin.getD []) with
            | error e => simp [ho] at hm
            | ok _ =>
              have le : (Thunk.mk fun _ => resolvesBefore (elabProgram p) (some sd.name, (elabFun p fd).name)).get =
                  true → (Thunk.mk fun _ => resolvesBefore p (some sd.name, fd.name)).get = true := fun hb => by
                change resolvesBefore (elabProgram p) (some sd.name, fd.name) = true at hb
                show resolvesBefore p (some sd.name, fd.name) = true
                exact resolution _ hb
              rw [originNames_weaker p fd _ _ le _ ho]
              simp only [ho] at hm ⊢
              cases hv : ownedByValue p fd (Thunk.mk fun _ => resolvesBefore p (some sd.name, fd.name))
                  (fd.origin.getD []) with
              | error e => simp [hv] at hm
              | ok x =>
                rw [ownedByValue_weaker p fd _ _ le _ (by cases x; exact hv)]
                simpa only [hv] using hm
      simp only [checkMethod, hm, bind, Except.bind] at ok
      simp only [checkMethod, kept, bind, Except.bind]
      exact h r ev ok
  deinits i sd has body mem := carry _ _
    (body_keeps p (.deinit i sd has body mem) strict ph false none (.inr resolution) (keeps _ _ (.deinit i sd has body mem)))

/-- Direct acceptance of the explicit program from one obligation per body
core and mode: the type core with its missing return and the flow core, in
each index mode that the source selects, and the type core with the folding
flag set when the source folds, together with `ResolutionKept`. The folded
pass asks nothing about resolution, and instantiation needs nothing
(`checkInstBodies_elaborateSource`). Each obligation is about the one
accepted source `s`, so its proof may use `accepted`. -/
theorem checkElaborated_of_cores (s : SourceProgram)
    (types : ∀ strict, Keeps true s.core strict .type false)
    (flow : ∀ strict, Keeps false s.core strict .flow false)
    (folded : programFolds s.core = true → Keeps false s.core false .type true)
    (resolution : ResolutionKept s.core) (accepted : checkProgram s.core = .ok ()) :
    checkElaborated (elaborateSource s) = .ok () :=
  checkElaborated_of_bodies s (programFolds_elabProgram _)
    (fun strict => phase_bodies _ strict .type (types strict) resolution _ fun _ _ h => h.checks)
    (fun strict => phase_bodies _ strict .flow (flow strict) resolution _ fun _ _ h => h.accepts)
    (fun f a b pair ok => (body_keeps _ pair false .type true none (.inl rfl) (folded f a b pair)).accepts ok)
    accepted

end MojoGrimoire.Check.ValidationPreservation
