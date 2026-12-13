import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoireProofs.Check.ProgramCases
import MojoGrimoire.Soundness.Statement

/-!
Acceptance of a program with any number of functions checks the body of
each of them in the flow phase, whatever the recorded declaration order.
The body of a function is checked from the frame of its parameters, and
an accepted program has a `main` for the run to call. The type phase
records the missing return of every function, and acceptance requires
that there is none: a body whose end is reachable returns nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Acceptance supplies successful results from both the ordinary type and flow phases. -/
theorem accepted_phases {prog : Program} (h : checkProgram prog = .ok ()) :
    ∃ missing, checkTypes prog false = .ok missing ∧ checkFlow prog false missing = .ok () := by
  cases ht : checkTypes prog false with
  | error err => simp [checkProgram, checkWithBodies, checkTiers, ht, bind, Except.bind] at h
  | ok missing =>
    refine ⟨missing, rfl, ?_⟩
    cases hf : checkFlow prog false missing with
    | error err => simp [checkProgram, checkWithBodies, checkTiers, ht, hf, bind, Except.bind] at h
    | ok => rfl

/-- The state just before the ordinary, non-strict pass of the type or flow
phase checks the body of `fd` up to its final stage: its parameters, bound
by their conventions, are its only locals. -/
def funStart (prog : Program) (fd : FunDecl) (phase : Phase) : Check.State :=
  { vars := bodyStates fd, live := true, stale := [], changes := [], phase,
    stage := .ends, folds := false, resolved := resolvedInOrder prog }

/-- The parameters of every function of an accepted program have distinct
names. -/
theorem accepted_params_distinct {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) : (fd.params.map Param.name).Nodup :=
  EntryPreservation.signature_distinct _ fd (TempPrefixPreservation.accepted_free accepted fd mem)

/-- A successful check of a function checked its whole body from the frame
of its parameters. -/
theorem checkFun_block {prog : Program} {fd : FunDecl} {phase : Phase} {r : BodyResult}
    (hc : checkFun prog false phase .ends fd = .ok r) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd phase) = .ok ((), st) := by
  cases hb : (checkBlock prog fd fd.body).run (funStart prog fd phase) with
  | ok pair => exact ⟨pair.2, rfl⟩
  | error err =>
    exfalso
    simp only [funStart, StateT.run] at hb
    unfold checkFun checkBody at hc
    cases h0 : checkFunctionName fd with
    | error e => simp [h0, bind, Except.bind] at hc
    | ok u0 =>
      cases h1 : checkConventions fd.name fd.params with
      | error e => simp [h0, h1, bind, Except.bind] at hc
      | ok u =>
        cases h2 : checkSignature prog fd with
        | error e => simp [h0, h1, h2, bind, Except.bind] at hc
        | ok v =>
          simp only [h0, h1, h2, bind, Except.bind] at hc
          split at hc
          · cases hc
          · simp only [StateT.run, StateT.bind, bind, Except.bind] at hc
            rw [hb] at hc
            cases hc

/-- Each function of an accepted program passes its full flow check. -/
theorem accepted_fun_flow {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ r, checkFun prog false .flow .ends fd = .ok r := by
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  exact TempPrefixPreservation.accepted_actions accepted _
    (TempPrefixPreservation.free_action prog i fd found)

/-- An accepted program declares the `main` that a run looks up. -/
theorem accepted_main {prog : Program} (accepted : checkProgram prog = .ok ()) :
    ∃ fd, findFun prog "main" = some fd ∧ fd ∈ prog.funs := by
  obtain ⟨missing, _, hf⟩ := accepted_phases accepted
  have main := ((ValidationPreservation.flow_iff prog false missing).mp hf).2.2
  obtain ⟨fd, found⟩ := Option.isSome_iff_exists.mp main
  exact ⟨fd, found, List.mem_of_find?_eq_some found⟩

/-- The flow check of every function of an accepted program covers its
whole body, from the frame of its parameters. -/
theorem accepted_fun_block {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .flow) = .ok ((), st) := by
  obtain ⟨r, hc⟩ := accepted_fun_flow accepted mem
  exact checkFun_block hc

/-- A loop that yields at every step it takes keeps a reflexive and
transitive relation from its start to its end, and keeps what each
element's step establishes, when the relation preserves it. -/
theorem forIn_yields {α σ ε : Type} (xs : List α) (f : α → σ → Except ε (ForInStep σ))
    (R : σ → σ → Prop) (D : α → σ → Prop) (refl : ∀ b, R b b)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (mono : ∀ {x b c}, D x b → R b c → D x c)
    (step : ∀ x ∈ xs, ∀ b r, f x b = .ok r → ∃ c, r = .yield c ∧ R b c ∧ D x c) :
    ∀ init s, forIn xs init f = .ok s → R init s ∧ ∀ x ∈ xs, D x s := by
  induction xs with
  | nil =>
    intro init s h
    cases h
    exact ⟨refl _, fun _ h => nomatch h⟩
  | cons x rest ih =>
    intro init s h
    rw [List.forIn_cons] at h
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at h
    | ok r =>
      obtain ⟨c, rfl, rc, dc⟩ := step x (List.mem_cons_self ..) init r hf
      simp only [hf, bind, Except.bind] at h
      obtain ⟨rs, ds⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) c s h
      refine ⟨trans rc rs, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact mono dc rs
      · exact ds y hy

/-- Locating the result of a body check that succeeds gives its missing
return, if any, at the body's name. -/
theorem located_ok {w : Name} {c : Except CheckError BodyResult} {out : List Rejection}
    (h : located w c = .ok out) : ∃ r ev, c = .ok (r, ev) ∧ ∀ e, r = some e → ⟨w, e⟩ ∈ out := by
  cases c with
  | error e => cases h
  | ok pair =>
    obtain ⟨r, ev⟩ := pair
    refine ⟨r, ev, rfl, fun e eq => ?_⟩
    subst eq
    cases h
    exact List.mem_singleton_self _

/-- The type phase records the missing return of each function among those
it gives, and requires that `main` takes no parameters. -/
theorem checkTypes_fun {prog : Program} {missing : List Rejection}
    (h : checkTypes prog false = .ok missing) {i : Nat} {fd : FunDecl} (found : prog.funs[i]? = some fd) :
    ∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
      (∀ e, r = some e → ⟨fd.name, e⟩ ∈ missing) ∧ (fd.name = "main" → fd.params = []) := by
  rw [checkTypes_eq] at h
  cases hd : Except.mapError (fun x => (⟨"", x⟩ : Rejection)) (checkDistinct (prog.structs.map (·.name))) with
  | error e => simp [hd, bind, Except.bind] at h
  | ok u =>
    simp only [hd, bind, Except.bind] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp only [pure, Except.pure] at h
      split at h
      · cases h
      · rename_i first ok1
        split at h
        · cases h
        · rename_i last ok2
          cases h
          obtain ⟨grow, _⟩ := forIn_yields _ _ (fun a b => a ⊆ b) (fun _ _ => True)
            (fun _ => List.Subset.refl _) (fun ab bc => List.Subset.trans ab bc) (fun _ _ => trivial)
            (fun x _ b r hr => by
              obtain ⟨sd, ms⟩ := x
              cases hc : checkStruct prog false sd ms with
              | error e => simp [hc] at hr
              | ok out =>
                simp only [hc] at hr
                cases hr
                exact ⟨_, rfl, List.subset_append_left _ _, trivial⟩) _ _ ok2
          have done := (forIn_yields _ _ (fun a b => a.1 ⊆ b.1)
            (fun d st => ∀ i fd, d = .func i → prog.funs[i]? = some fd →
              (∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
                ∀ e, r = some e → (⟨fd.name, e⟩ : Rejection) ∈ st.1) ∧
              (fd.name = "main" → fd.params = []))
            (fun _ => List.Subset.refl _) (fun ab bc => List.Subset.trans ab bc)
            (fun d sub i fd eq f => by
              obtain ⟨⟨r, ev, c, m⟩, mainP⟩ := d i fd eq f
              exact ⟨⟨r, ev, c, fun e h => sub (m e h)⟩, mainP⟩)
            (fun x _ b r hr => ?_) _ _ ok1).2 (.func i)
            ((typeOrder_perm prog).mem_iff.mpr (TempPrefixPreservation.schedule_fun prog i fd found)) i fd rfl found
          · obtain ⟨⟨r, ev, c, m⟩, mainP⟩ := done
            exact ⟨r, ev, c, fun e h => grow (m e h), mainP⟩
          · obtain ⟨mi, se, de, st⟩ := b
            cases x with
            | struct j ms =>
              simp only at hr
              split at hr
              · rename_i sd _
                cases hs : resolveStruct prog (prog.structs.length + 1) [] st sd.name with
                | error e => simp [hs] at hr
                | ok st' =>
                  simp only [hs] at hr
                  cases hr
                  exact ⟨_, rfl, List.Subset.refl _, fun _ _ eq => nomatch eq⟩
              · cases hr
                exact ⟨_, rfl, List.Subset.refl _, fun _ _ eq => nomatch eq⟩
            | func j =>
              simp only at hr
              split at hr
              · rename_i g gfound
                have finish : ∀ (seen started : List Name) (tail : Except Rejection PUnit) (r : ForInStep _),
                    (g.name = "main" → g.params = []) →
                    (do
                      let out ← located g.name (checkFun prog false .type .ends g)
                      tail
                      pure (ForInStep.yield (mi ++ out, seen, de, started))) = Except.ok r →
                    ∃ c, r = .yield c ∧ mi ⊆ c.1 ∧ ∀ i fd, Decl.func j = .func i →
                      prog.funs[i]? = some fd → (∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
                        ∀ e, r = some e → (⟨fd.name, e⟩ : Rejection) ∈ c.1) ∧
                      (fd.name = "main" → fd.params = []) := by
                  intro seen started tail r mainP eq
                  cases hl : located g.name (checkFun prog false .type .ends g) with
                  | error e => simp [hl, bind, Except.bind] at eq
                  | ok out =>
                    cases ht : tail with
                    | error e => simp [hl, ht, bind, Except.bind] at eq
                    | ok _ =>
                    simp only [hl, ht, bind, Except.bind, pure, Except.pure] at eq
                    cases eq
                    refine ⟨_, rfl, List.subset_append_left _ _, fun i fd eq f => ?_⟩
                    cases eq
                    rw [gfound] at f
                    cases f
                    obtain ⟨r, ev, c, m⟩ := located_ok hl
                    exact ⟨⟨r, ev, c, fun e h => List.mem_append_right _ (m e h)⟩, mainP⟩
                split at hr
                · simp [throw, throwThe, MonadExceptOf.throw] at hr
                · obtain ⟨_, _, hr⟩ := ReceiverPreservation.bind_ok _ _ hr
                  obtain ⟨_, _, hr⟩ := ReceiverPreservation.bind_ok _ _ hr
                  obtain ⟨started, _, hr⟩ := ReceiverPreservation.bind_ok _ _ hr
                  split at hr
                  · cases hsig : Except.mapError (fun x => (⟨"main", x⟩ : Rejection)) (checkSignature prog g) with
                    | error e => simp [hsig] at hr
                    | ok _ =>
                      simp only [hsig] at hr
                      split at hr
                      · rename_i shape
                        exact finish _ started _ _ (fun _ => List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp shape).1) hr
                      · simp [throw, throwThe, MonadExceptOf.throw] at hr
                  · rename_i notMain
                    exact finish _ started _ _ (fun h => absurd (by simp [h]) notMain) hr
              · cases hr
                refine ⟨_, rfl, List.Subset.refl _, fun i fd eq f => ?_⟩
                cases eq
                rename_i absent _
                simp_all

/-- A function of an accepted program has no missing return: the type
phase checks its whole body, and the end of the body is unreachable unless
the function returns nothing. -/
theorem accepted_fun_ends {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .type) = .ok ((), st) ∧
      (st.live = true → fd.result = .noneType) := by
  obtain ⟨missing, typed, flow⟩ := accepted_phases accepted
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r, ev, hc, recorded, -⟩ := checkTypes_fun typed found
  have notFound := ((ValidationPreservation.flow_iff prog false missing).mp flow).1 _
    (TempPrefixPreservation.free_action prog i fd found)
  have absent : r = none := by
    cases r with
    | none => rfl
    | some e =>
      have := List.find?_eq_none.mp notFound _ (recorded e rfl)
      simp at this
  subst absent
  obtain ⟨st, hb⟩ := checkFun_block hc
  refine ⟨st, hb, fun live => ?_⟩
  unfold checkFun checkBody at hc
  cases h0 : checkFunctionName fd with
  | error e => simp [h0, bind, Except.bind] at hc
  | ok u0 =>
    cases h1 : checkConventions fd.name fd.params with
    | error e => simp [h0, h1, bind, Except.bind] at hc
    | ok u =>
      cases h2 : checkSignature prog fd with
      | error e => simp [h0, h1, h2, bind, Except.bind] at hc
      | ok v =>
        simp only [h0, h1, h2, bind, Except.bind] at hc
        split at hc
        · cases hc
        · simp only [funStart, StateT.run] at hb
          simp only [StateT.run, StateT.bind, bind, Except.bind] at hc
          rw [hb] at hc
          cases ex : exitOutside fd.body with
          | some k => simp [ex, StateT.pure, pure, Except.pure] at hc
          | none =>
            simp only [ex, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
              pure, Except.pure, live, Bool.not_true, Bool.false_eq_true, ite_false] at hc
            cases eq : fd.result == Ty.noneType with
            | true => exact eq_of_beq eq
            | false =>
              simp [bne, eq, StateT.pure, pure, Except.pure] at hc

/-- The `main` of an accepted program takes no parameters. -/
theorem accepted_main_params {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (found : findFun prog "main" = some fd) : fd.params = [] := by
  obtain ⟨missing, typed, -⟩ := accepted_phases accepted
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have name : fd.name = "main" := eq_of_beq (List.find?_some (p := fun g : FunDecl => g.name == "main") found)
  obtain ⟨_, _, _, _, mainP⟩ := checkTypes_fun typed at_
  exact mainP name

end MojoGrimoire.Soundness
