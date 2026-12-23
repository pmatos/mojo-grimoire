import MojoGrimoireProofs.Check.ElaborationValidation
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationSwapBase
import MojoGrimoireProofs.Check.ElaborationFold
import MojoGrimoireProofs.Check.EnvCases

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

theorem checkBody_core (p : Program) (strict : Bool) (ph : Phase) (st : Stage) (fd : FunDecl)
    (folds : Bool) (owner : Option (Option Name)) (resolved : List Name) :
    checkBody p strict ph st fd folds owner resolved = (do
      checkSignature p fd
      checkOrigin p fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, fd.name))
      let (m, s) ← (bodyCore p fd).run (initial fd strict ph st folds resolved)
      pure (m, s.events)) := rfl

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

theorem signature_lowered (p : Program) {a b : FunDecl} (h : SameSig a b) :
    checkSignature (elabProgram p) b = checkSignature p a := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [checkSignature, h.params, h.result, validTy_eq, typeError_names _ _ names]

theorem origin_lowered (p : Program) {a b : FunDecl} (h : SameSig a b) (t : Thunk Bool) :
    checkOrigin (elabProgram p) b t = checkOrigin p a t := by
  simp only [checkOrigin, registerOrigins, h.origin, h.params, h.name, byValueIn_eq, registerOrigin_eq]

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
        cases hs : checkSignature p fd with
        | error e => simp [hs, bind, Except.bind] at hm
        | ok _ =>
          simp only [hs, bind, Except.bind] at hm ⊢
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
            cases hv : registerOrigins p fd (Thunk.mk fun _ => resolvesBefore p (some sd.name, fd.name))
                (fd.origin.getD []) with
            | error e => simp [hv] at hm
            | ok x =>
              rw [registerOrigins_weaker p fd _ _ le _ (by cases x; exact hv)]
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
