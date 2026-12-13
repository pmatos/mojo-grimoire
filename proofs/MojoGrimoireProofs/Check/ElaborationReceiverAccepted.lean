import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoireProofs.Check.ProgramCases

/-!
An accepted program has structs of distinct names, so a struct's name finds
that struct, and the type phase resolves every struct, so each has fields
of distinct names. A destructor's elaboration drops its fields by name, so
it relies on both.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab ValidationPreservation TempPrefixPreservation

/-- Every struct named in `started` is found and its fields pass their checks. -/
def Resolved (p : Program) (started : List Name) : Prop :=
  ∀ s ∈ started, ∃ sd, findStruct p s = some sd ∧ (checkFieldDecls p sd).result = .ok ()

theorem forIn_inv {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (step : ∀ x ∈ xs, ∀ b r, P b → f x b = .ok r → P r.value) :
    ∀ init out, P init → forIn xs init f = .ok out → P out := by
  induction xs with
  | nil => intro init out h run; cases run; exact h
  | cons x rest ih =>
    intro init out h run
    rw [List.forIn_cons] at run
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at run
    | ok r =>
      have pr := step x List.mem_cons_self init r h hf
      simp only [hf, bind, Except.bind] at run
      cases r with
      | done c => cases run; exact pr
      | yield c => exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c out pr run

theorem bind_ok {ε α β : Type} (a : Except ε α) (f : α → Except ε β) {v : β} (h : (a >>= f) = .ok v) :
    ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem resolve_grows (p : Program) (fuel : Nat) : ∀ stack started s out,
    resolveStruct p fuel stack started s = .ok out → Resolved p started →
    Resolved p out ∧ started ⊆ out ∧ ((findStruct p s).isSome → s ∈ out) := by
  induction fuel with
  | zero => intro stack started s out run; simp [resolveStruct] at run
  | succ fuel ih =>
    intro stack started s out run inv
    unfold resolveStruct at run
    split at run
    · rename_i has; cases run; exact ⟨inv, List.Subset.refl _, fun _ => by simpa using has⟩
    · rename_i fresh
      split at run
      · cases run; rename_i none; exact ⟨inv, List.Subset.refl _, fun h => by simp [none] at h⟩
      · rename_i sd found
        cases conf : checkConformances sd with
        | error e => simp [conf, Except.mapError, bind, Except.bind] at run
        | ok _ =>
        cases triv : checkTrivialDestructor sd with
        | error e => simp [conf, triv, Except.mapError, bind, Except.bind] at run
        | ok _ =>
        simp only [conf, triv, Except.mapError, bind, Except.bind] at run
        generalize inits : (forIn (checkFieldDecls p sd).reached (s :: started) _ :
          Except Rejection (List Name)) = next at run
        cases next with
        | error e => cases run
        | ok reached =>
        simp only at run
        cases fields : (checkFieldDecls p sd).result with
        | error e => simp [fields] at run
        | ok u =>
          simp only [fields] at run
          generalize loop : (forIn sd.fields reached _ : Except Rejection (List Name)) = loop0 at run
          cases loop0 with
          | error err => cases run
          | ok final =>
            cases rep : (repeatedFieldwise sd && !trivialMisfit p sd) with
            | true => simp [rep, throw, throwThe, MonadExceptOf.throw] at run
            | false =>
              simp only [rep, Bool.false_eq_true, ite_false] at run
              cases misfit : trivialMisfit p sd with
              | true => simp [misfit, throw, throwThe, MonadExceptOf.throw] at run
              | false =>
                cases copy : checkCopyField sd with
                | error e => simp [misfit, copy] at run
                | ok w =>
                    simp only [misfit, Bool.false_eq_true, ite_false, copy] at run
                    cases run
                    let P : List Name → Prop := fun b => Resolved p b ∧ s :: started ⊆ b
                    have start : P (s :: started) := by
                      refine ⟨?_, List.Subset.refl _⟩
                      intro x mem
                      rcases List.mem_cons.mp mem with rfl | rest
                      · exact ⟨sd, found, by cases u; exact fields⟩
                      · exact inv x rest
                    have params := forIn_inv (checkFieldDecls p sd).reached _ P (by
                        intro v _ b r hb step
                        cases inner : resolveStruct p fuel (s :: stack) b v with
                        | error e => rw [inner] at step; cases step
                        | ok b' =>
                          rw [inner] at step; cases step
                          obtain ⟨res, sub, _⟩ := ih _ _ _ _ inner hb.1
                          exact ⟨res, List.Subset.trans hb.2 sub⟩) (s :: started) reached start inits
                    have done := forIn_inv sd.fields _ P (by
                        intro x _ b r hb step
                        obtain ⟨name, t⟩ := x
                        simp only at step
                        split at step
                        · split at step
                          · split at step
                            · cases inner : resolveStruct p fuel (s :: stack) b _ with
                              | error e => rw [inner] at step; cases step
                              | ok b' =>
                                rw [inner] at step; cases step
                                obtain ⟨res, sub, _⟩ := ih _ _ _ _ inner hb.1
                                exact ⟨res, List.Subset.trans hb.2 sub⟩
                            · split at step
                              · simp [throw, throwThe, MonadExceptOf.throw] at step
                              · cases step; exact hb
                          · cases step; exact hb
                        · cases step; exact hb) reached out params loop
                    exact ⟨done.1, fun x mem => done.2 (List.mem_cons_of_mem _ mem), fun _ => done.2 List.mem_cons_self⟩

/-- Resolving the struct that a signature reaches keeps every struct
resolved, and resolves only more. -/
theorem resolveReached_grows (p : Program) (started out : List Name) (o : Option Name)
    (run : resolveReached p started o = .ok out) (inv : Resolved p started) :
    Resolved p out ∧ started ⊆ out := by
  cases o with
  | none =>
    cases run
    exact ⟨inv, List.Subset.refl _⟩
  | some v =>
    obtain ⟨res, sub, _⟩ := resolve_grows p (p.structs.length + 1) [] started v out run inv
    exact ⟨res, sub⟩

/-- Resolving the structs that a list of parameters reaches keeps every
struct resolved, and resolves only more. -/
theorem resolveParams_grows (p : Program) (who : Name) :
    ∀ (qs : List Param) (seen started out : List Name),
      resolveParams p who seen started qs = .ok out → Resolved p started →
      Resolved p out ∧ started ⊆ out := by
  intro qs
  induction qs with
  | nil =>
    intro seen started out run inv
    cases run
    exact ⟨inv, List.Subset.refl _⟩
  | cons q qs ih =>
    intro seen started out run inv
    unfold resolveParams at run
    cases hv : validTy p q.ty with
    | false => simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at run
    | true =>
      cases rc : resolveConformances p (tyStructs q.ty) with
      | error e => simp [hv, rc, bind, Except.bind] at run
      | ok _ =>
      cases hd : (q.conv == .deinit) with
      | true => simp [hv, rc, hd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at run
      | false =>
        simp [hv, rc, hd] at run
        obtain ⟨_, _, run⟩ := bind_ok _ _ run
        obtain ⟨st, rs, rest⟩ := bind_ok _ _ run
        obtain ⟨res, sub⟩ := resolveReached_grows p started st _ rs inv
        by_cases hs : q.name ∈ seen
        · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
        · simp [hs] at rest
          obtain ⟨res2, sub2⟩ := ih (q.name :: seen) st out rest res
          exact ⟨res2, List.Subset.trans sub sub2⟩

/-- A free function's signature keeps every struct resolved, and resolves
only more. -/
theorem resolveSignature_grows (p : Program) (started : List Name) (fd : FunDecl) (out : List Name)
    (run : resolveSignature p started fd = .ok out) (inv : Resolved p started) :
    Resolved p out ∧ started ⊆ out := by
  unfold resolveSignature at run
  obtain ⟨st, rts, rest⟩ := bind_ok _ _ run
  obtain ⟨res, sub⟩ := resolveParams_grows p fd.name fd.params [] started st rts inv
  cases hv : (fd.result == .noneType || validTy p fd.result) with
  | false => simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  | true =>
    cases rc : resolveConformances p (tyStructs fd.result) with
    | error e => simp [hv, rc, bind, Except.bind] at rest
    | ok _ =>
    simp [hv, rc] at rest
    obtain ⟨res2, sub2⟩ := resolveReached_grows p st out _ rest res
    exact ⟨res2, List.Subset.trans sub sub2⟩

theorem forIn_marks {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (R : σ → σ → Prop) (D : α → σ → Prop) (refl : ∀ b, R b b) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (mono : ∀ {x b c}, D x b → R b c → D x c)
    (step : ∀ x ∈ xs, ∀ b r, P b → f x b = .ok r → ∃ c, r = .yield c ∧ P c ∧ R b c ∧ D x c) :
    ∀ init out, P init → forIn xs init f = .ok out → P out ∧ R init out ∧ ∀ x ∈ xs, D x out := by
  induction xs with
  | nil => intro init out h run; cases run; exact ⟨h, refl _, fun _ m => nomatch m⟩
  | cons x rest ih =>
    intro init out h run
    rw [List.forIn_cons] at run
    obtain ⟨r, hf, run⟩ := bind_ok _ _ run
    obtain ⟨c, rfl, pc, rc, dc⟩ := step x List.mem_cons_self init r h hf
    obtain ⟨po, ro, dsx⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c out pc run
    refine ⟨po, trans rc ro, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mono dc ro
    · exact dsx y hy

abbrev TypesAcc := List Rejection × List Name × List (StructDecl × List Member) × List Name

theorem types_fields (p : Program) (strict : Bool) (missing : List Rejection) (ok : checkTypes p strict = .ok missing)
    (i : Nat) (sd : StructDecl) (hs : p.structs[i]? = some sd) (ms : List Member) (sched : Decl.struct i ms ∈ p.declOrder) :
    ∃ sd', findStruct p sd.name = some sd' ∧ (checkFieldDecls p sd').result = .ok () := by
  rw [checkTypes_eq] at ok
  dsimp only at ok
  obtain ⟨u, distinct, rest⟩ := bind_ok _ _ ok
  split at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  · obtain ⟨st, loop, fin⟩ := bind_ok _ _ rest
    have marks := forIn_marks (typeOrder p) _ (fun b : TypesAcc => Resolved p b.2.2.2) (fun b c : TypesAcc => b.2.2.2 ⊆ c.2.2.2)
      (fun d c => ∀ j ms' sd', d = .struct j ms' → p.structs[j]? = some sd' → sd'.name ∈ c.2.2.2)
      (fun _ => List.Subset.refl _) (fun ab bc => List.Subset.trans ab bc)
      (fun h sub j ms' sd' eq found => sub (h j ms' sd' eq found)) (by
        intro d _ b r hb step
        have thrown {β : Type} (e : Rejection) (k : PUnit → Except Rejection β) (v : β) :
            ((throw e : Except Rejection PUnit) >>= k) ≠ .ok v := by
          intro h; cases h
        cases d with
        | func k =>
          have same : ∀ (started : List Name), Resolved p started → b.2.2.2 ⊆ started →
              ∀ c : TypesAcc, started = c.2.2.2 →
              ∃ c', ForInStep.yield c = ForInStep.yield c' ∧
                Resolved p c'.2.2.2 ∧ b.2.2.2 ⊆ c'.2.2.2 ∧
                ∀ j ms' sd', Decl.func k = .struct j ms' → p.structs[j]? = some sd' → sd'.name ∈ c'.2.2.2 := by
            intro started res sub c eq
            exact ⟨c, rfl, eq ▸ res, eq ▸ sub, fun _ _ _ e => by cases e⟩
          simp only at step
          split at step
          · split at step
            · exact absurd step (thrown _ _ _)
            · obtain ⟨_, _, step⟩ := bind_ok _ _ step
              obtain ⟨_, _, step⟩ := bind_ok _ _ step
              obtain ⟨started, rsig, step⟩ := bind_ok _ _ step
              obtain ⟨res, sub⟩ := resolveSignature_grows p b.2.2.2 _ started rsig hb
              split at step
              · obtain ⟨_, _, step⟩ := bind_ok _ _ step
                split at step
                · obtain ⟨_, _, step⟩ := bind_ok _ _ step
                  obtain ⟨_, _, step⟩ := bind_ok _ _ step; cases step
                  exact same started res sub _ rfl
                · exact absurd step (thrown _ _ _)
              · obtain ⟨_, _, step⟩ := bind_ok _ _ step
                obtain ⟨_, _, step⟩ := bind_ok _ _ step; cases step
                exact same started res sub _ rfl
          · cases step
            exact same b.2.2.2 hb (List.Subset.refl _) _ rfl
        | struct k ms' =>
          simp only at step
          split at step
          · rename_i sd' found'
            obtain ⟨st', res, step⟩ := bind_ok _ _ step
            cases step
            obtain ⟨r1, sub, has⟩ := resolve_grows p _ _ _ _ _ res hb
            refine ⟨_, rfl, r1, sub, ?_⟩
            intro j ms'' sd'' eq found''
            cases eq
            rw [found'] at found''
            cases found''
            apply has
            apply List.find?_isSome.mpr
            exact ⟨sd', List.mem_of_getElem? found', by simp⟩
          · cases step
            exact ⟨_, rfl, hb, List.Subset.refl _, fun j ms'' sd'' eq found'' => by
              cases eq; rename_i absent; exact (absent _ found'').elim⟩) _ _ (fun _ m => by simp at m) loop
    obtain ⟨res, _, ds⟩ := marks
    exact res _ (ds _ ((typeOrder_perm p).mem_iff.mpr sched) i ms sd rfl hs)

theorem schedule_struct (p : Program) (i : Nat) (sd : StructDecl) (hs : p.structs[i]? = some sd) :
    ∃ ms, Decl.struct i ms ∈ p.declOrder := by
  have idx := range_of_get hs
  unfold Program.declOrder
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have ok := h.2
    simp only [Program.completeOrder, Bool.and_eq_true, List.size_toArray] at ok
    have mem := (completeIndices_perm ok.1.2).mem_iff.mpr idx
    obtain ⟨d, hd, shape⟩ := List.mem_filterMap.mp mem
    cases d with
    | func k => cases shape
    | struct k ms => cases shape; exact ⟨ms, hd⟩
  · refine ⟨sd.defaultMembers, ?_⟩
    apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨(i, sd), ?_, rfl⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_range (List.mem_range.mp idx), hs⟩⟩

theorem find_unique (structs : List StructDecl) (distinct : (structs.map (·.name)).Nodup) (sd : StructDecl)
    (mem : sd ∈ structs) : structs.find? (·.name == sd.name) = some sd := by
  induction structs with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : a.name ≠ sd.name := fun eq => fresh (List.mem_map.mpr ⟨sd, later, eq.symm⟩)
      simp [ne, ih tail later]

theorem accepted_types {p : Program} (ok : checkProgram p = .ok ()) : ∃ missing, checkTypes p false = .ok missing := by
  change checkWithBodies p (Thunk.mk fun _ => elabProgram p) = .ok () at ok
  obtain ⟨first, _⟩ := (checks_iff _ _).mp ok
  obtain ⟨⟨missing, typed, _⟩, _⟩ := (tiers_iff _ _ _).mp first
  exact ⟨missing, typed⟩

/-- In an accepted program a struct's name finds it, and its fields have
distinct names. -/
theorem accepted_struct {p : Program} (ok : checkProgram p = .ok ()) (i : Nat) (sd : StructDecl)
    (hs : p.structs[i]? = some sd) :
    findStruct p sd.name = some sd ∧ (sd.fields.map (·.1)).Nodup := by
  obtain ⟨missing, typed⟩ := accepted_types ok
  have names : (p.structs.map (·.name)).Nodup := by
    have t := typed
    rw [checkTypes_eq] at t
    dsimp only at t
    obtain ⟨u, distinct, _⟩ := bind_ok _ _ t
    cases d : checkDistinct (p.structs.map (·.name)) with
    | error e => simp [d, Except.mapError] at distinct
    | ok v => exact EntryPreservation.distinct_of_check _ d
  have found : findStruct p sd.name = some sd := find_unique _ names sd (List.mem_of_getElem? hs)
  obtain ⟨ms, sched⟩ := schedule_struct p i sd hs
  obtain ⟨sd', found', fields⟩ := types_fields p false missing typed i sd hs ms sched
  rw [found] at found'
  cases found'
  refine ⟨found, ?_⟩
  cases d : checkDistinct (sd.fields.map (·.1)) with
  | error e => simp [checkFieldDecls, checkFieldNames, d, bind, Except.bind, SeqRight.seqRight] at fields
  | ok v => exact EntryPreservation.distinct_of_check _ d

end MojoGrimoire.Check.ReceiverPreservation
