import MojoGrimoireProofs.Check.ElaborationSignatureValidity
import MojoGrimoireProofs.Check.PointerReads
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted
import MojoGrimoireProofs.Check.ElaborationEntry
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate
import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Check.ElaborationCallState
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

/-- A check in sequence succeeds only if each part does. -/
theorem except_bind {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {v : β} (h : (a >>= f) = .ok v) :
    ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-- What a list literal moves is checked beside the flow of a program, which passes its own check. -/
theorem withLiteralMoves_ok {prog : Program} {check : Except Rejection Unit} (h : withLiteralMoves prog check = .ok ()) :
    check = .ok () := by
  cases check with
  | ok => rfl
  | error r =>
    simp only [withLiteralMoves] at h
    split at h
    · obtain ⟨_, _, h⟩ := except_bind h
      cases h
    · cases h

/-- Acceptance of a program of one file supplies successful results from both
the ordinary type and flow phases. -/
theorem accepted_phases {prog : Program} (plain : PlainStructs prog) (h : checkProgram prog = .ok ()) :
    ∃ missing abandoned, checkTypes prog false = .ok missing ∧ checkFlow prog false missing abandoned = .ok () := by
  obtain ⟨missing, decls, rest⟩ := except_bind h
  have part : flowPart prog = (prog, fun _ => true) := by
    unfold flowPart
    rw [plain.oneFile]
    rfl
  rw [part] at rest
  obtain ⟨⟨⟩, flow, -⟩ := except_bind rest
  have all : missing.filter (fun _ => true) = missing := List.filter_eq_self.mpr fun _ _ => rfl
  simp only [all] at flow
  refine ⟨missing, _, ?_, withLiteralMoves_ok flow⟩
  simp only [checkDecls] at decls
  split at decls
  · next types =>
    cases decls
    obtain ⟨_, typed, more⟩ := except_bind types
    split at more
    · cases more
    obtain ⟨_, _, last⟩ := except_bind more
    cases last
    exact typed
  · split at decls <;> cases decls

/-- The state just before the ordinary, non-strict pass of the type or flow
phase checks the body of `fd` up to its final stage: its parameters, bound
by their conventions, are its only locals. -/
def funStart (prog : Program) (fd : FunDecl) (phase : Phase) : Check.State :=
  { vars := bodyStates prog fd, live := true, stale := [], changes := .empty, phase,
    stage := .ends, resolved := resolvedInOrder prog, raises := fd.raises.written,
    kept := registerParams prog fd }

/-- A successful check of a function that is no instance checked its
signature, and its whole body from the frame of its parameters. What the
end of the body leaves decides whether a return is missing. -/
theorem checkFun_parts {prog : Program} {fd : FunDecl} {phase : Phase} {r : BodyResult}
    (own : isInstance prog fd.name = false) (available : isUnavailable prog fd.name = false)
    (hc : checkFun prog false phase .ends fd = .ok r) :
    checkSignature prog fd = .ok () ∧ ((∀ p ∈ fd.params, holdsPointer p.ty = false) →
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd phase) = .ok ((), st) ∧
      (r.1 = none → st.live = true → fd.result = .noneType)) := by
  unfold checkFun at hc
  simp only [own, Bool.false_eq_true, ite_false] at hc
  obtain ⟨_, _, hc⟩ := except_bind hc
  obtain ⟨_, _, hc⟩ := except_bind hc
  replace hc : checkBody prog false phase .ends fd (some none) = .ok r := by
    split at hc
    · exact hc
    · obtain ⟨_, _, hc⟩ := except_bind hc
      obtain ⟨_, _, hc⟩ := except_bind hc
      obtain ⟨_, _, hc⟩ := except_bind hc
      exact hc
  unfold checkBody at hc
  obtain ⟨⟨⟩, signature, hc⟩ := except_bind hc
  obtain ⟨_, _, hc⟩ := except_bind hc
  simp only [available, Bool.false_eq_true, ite_false] at hc
  obtain ⟨⟨missing, last⟩, body, hc⟩ := except_bind hc
  replace hc : r = (missing <|> if phase == .flow && blockUnraised fd.body then some .raisingCall else none, last.events) := by
    split at hc
    · obtain ⟨_, _, hc⟩ := except_bind hc
      obtain ⟨_, _, hc⟩ := except_bind hc
      cases hc; rfl
    · cases hc; rfl
  cases hc
  obtain ⟨⟨⟩, st, block, body⟩ := CallInput.bind_success body
  refine ⟨signature, fun plain => ?_⟩
  rw [Check.openStates_plain prog plain, List.append_nil] at block
  refine ⟨st, block, fun none live => ?_⟩
  replace none : missing = Option.none := by cases missing <;> first | rfl | cases none
  subst none
  split at body
  · cases body
  · obtain ⟨_, _, got, body⟩ := CallInput.bind_success body
    cases got
    simp only [live, Bool.not_true, Bool.false_eq_true, ite_false] at body
    split at body
    · cases body
    · next h =>
      simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at h
      exact h.1

/-- A successful check of a function checked its whole body from the frame
of its parameters. -/
theorem checkFun_block {prog : Program} {fd : FunDecl} {phase : Phase} {r : BodyResult}
    (own : isInstance prog fd.name = false) (available : isUnavailable prog fd.name = false)
    (params : ∀ p ∈ fd.params, holdsPointer p.ty = false)
    (hc : checkFun prog false phase .ends fd = .ok r) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd phase) = .ok ((), st) := by
  obtain ⟨st, block, -⟩ := (checkFun_parts own available hc).2 params
  exact ⟨st, block⟩

/-- Each function of an accepted program passes its full flow check. -/
theorem accepted_fun_flow {prog : Program} (plain : PlainStructs prog) (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ r, checkFun prog false .flow .ends fd = .ok r := by
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨missing, abandoned, _, flow⟩ := accepted_phases plain accepted
  exact (((ValidationPreservation.flow_iff prog false missing abandoned).mp flow).2.1 _
    (TempPrefixPreservation.free_action prog i fd found)).1

/-- The parameters of every function of an accepted program have distinct
names. -/
theorem accepted_params_distinct {prog : Program} (plain : PlainStructs prog)
    (accepted : checkProgram prog = .ok ()) {fd : FunDecl} (mem : fd ∈ prog.funs) :
    (fd.params.map Param.name).Nodup := by
  obtain ⟨r, checked⟩ := accepted_fun_flow plain accepted mem
  exact EntryPreservation.signature_distinct _ fd (checkFun_parts (plain.notInstance _) (plain.available _ mem) checked).1

/-- The function that a name with no turns finds is declared under it. -/
theorem findFun_declared {prog : Program} {f : Name} {fd : FunDecl} (unturned : f.startsWith "#" = false)
    (found : findFun prog f = some fd) : prog.funs.find? (·.name == f) = some fd := by
  unfold findFun at found
  simpa [unturned] using found

/-- An accepted program declares the `main` that a run looks up. -/
theorem accepted_main {prog : Program} (plain : PlainStructs prog) (accepted : checkProgram prog = .ok ()) :
    ∃ fd, findFun prog "main" = some fd ∧ fd ∈ prog.funs := by
  obtain ⟨missing, abandoned, _, hf⟩ := accepted_phases plain accepted
  have main := ((ValidationPreservation.flow_iff prog false missing abandoned).mp hf).2.2
  obtain ⟨fd, found⟩ := Option.isSome_iff_exists.mp main
  exact ⟨fd, found, List.mem_of_find?_eq_some (findFun_declared (by decide +kernel) found)⟩

/-- The flow check of every function of an accepted program covers its
whole body, from the frame of its parameters. -/
theorem accepted_fun_block {prog : Program} (plain : PlainStructs prog) (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) (params : ∀ p ∈ fd.params, holdsPointer p.ty = false) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .flow) = .ok ((), st) := by
  obtain ⟨r, hc⟩ := accepted_fun_flow plain accepted mem
  exact checkFun_block (plain.notInstance _) (plain.available _ mem) params hc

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
  | error e => unfold located at h; split at h <;> first | (cases h; done) | simp_all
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
  unfold checkTypes at h
  obtain ⟨_, _, h⟩ := except_bind h
  obtain ⟨_, _, h⟩ := except_bind h
  obtain ⟨last, loop, h⟩ := except_bind h
  obtain ⟨out, structs, h⟩ := except_bind h
  dsimp only at h
  split at h
  · obtain ⟨_, bad, _⟩ := except_bind h
    cases bad
  cases h
  have members {xs : List (StructDecl × List Member)} {first last : List Rejection}
      (h : (forIn xs first fun x missing => do
        let more ← checkStruct prog false x.1 x.2
        pure (ForInStep.yield (missing ++ more))) = Except.ok last) : first ⊆ last :=
    (forIn_yields _ _ (fun a b => a ⊆ b) (fun _ _ => True)
      (fun _ => List.Subset.refl _) (fun ab bc => List.Subset.trans ab bc) (fun _ _ => trivial)
      (fun x _ b r hr => by
        obtain ⟨more, _, hr⟩ := except_bind hr
        cases hr
        exact ⟨_, rfl, List.subset_append_left _ _, trivial⟩) _ _ h).1
  have grow := members structs
  have done := (forIn_yields _ _ (fun a b => a.1 ⊆ b.1)
    (fun d st => ∀ i fd, d = .func i → prog.funs[i]? = some fd →
      (∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
        ∀ e, r = some e → (⟨fd.name, e⟩ : Rejection) ∈ st.1) ∧
      (fd.name = "main" → fd.params = []))
    (fun _ => List.Subset.refl _) (fun ab bc => List.Subset.trans ab bc)
    (fun d sub i fd eq f => by
      obtain ⟨⟨r, ev, c, m⟩, mainP⟩ := d i fd eq f
      exact ⟨⟨r, ev, c, fun e h => sub (m e h)⟩, mainP⟩)
    (fun x _ b r hr => ?_) _ _ loop).2 (.func i)
    ((typeOrder_perm prog).mem_iff.mpr (TempPrefixPreservation.schedule_fun prog i fd found)) i fd rfl found
  · obtain ⟨⟨r, ev, c, m⟩, mainP⟩ := done
    exact ⟨r, ev, c, fun e h => grow (m e h), mainP⟩
  · obtain ⟨mi, se, de, st, im⟩ := b
    extract_lets _ _ _ _ _ _ _ _ name visit at hr
    have key : ∀ mi de im, visit () mi de im = .ok r → ∃ c, r = .yield c ∧ mi ⊆ c.1 ∧
        ∀ i fd, x = .func i → prog.funs[i]? = some fd →
          (∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
            ∀ e, r = some e → (⟨fd.name, e⟩ : Rejection) ∈ c.1) ∧ (fd.name = "main" → fd.params = []) := by
      intro mi de im hr
      dsimp only [visit] at hr
      split at hr
      · next j _ _ =>
        split at hr
        · next g gfound =>
          split at hr
          · obtain ⟨_, bad, _⟩ := except_bind hr
            cases bad
          obtain ⟨_, _, hr⟩ := except_bind hr
          obtain ⟨_, _, hr⟩ := except_bind hr
          obtain ⟨started, _, hr⟩ := except_bind hr
          have finish (mainP : g.name = "main" → g.params = [])
              (hr : (do
                let more ← located g.name (checkFun prog false .type .ends g)
                (unknownDecorators prog .function g.name).mapError (⟨g.name, ·⟩)
                laterDecls prog started g.name
                pure (ForInStep.yield (mi ++ more, g.name :: se, de, started, im))) = Except.ok r) :
              ∃ c, r = .yield c ∧ mi ⊆ c.1 ∧ ∀ i fd, Decl.func j = .func i → prog.funs[i]? = some fd →
                (∃ r ev, checkFun prog false .type .ends fd = .ok (r, ev) ∧
                  ∀ e, r = some e → (⟨fd.name, e⟩ : Rejection) ∈ c.1) ∧ (fd.name = "main" → fd.params = []) := by
            obtain ⟨more, body, hr⟩ := except_bind hr
            obtain ⟨_, _, hr⟩ := except_bind hr
            obtain ⟨_, _, hr⟩ := except_bind hr
            cases hr
            refine ⟨_, rfl, List.subset_append_left _ _, fun i fd eq f => ?_⟩
            cases eq
            rw [gfound] at f
            cases f
            obtain ⟨r, ev, c, m⟩ := located_ok body
            exact ⟨⟨r, ev, c, fun e h => List.mem_append_right _ (m e h)⟩, mainP⟩
          split at hr
          · obtain ⟨_, _, hr⟩ := except_bind hr
            split at hr
            · next shape => exact finish (fun _ => List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1) hr
            · obtain ⟨_, bad, _⟩ := except_bind hr
              cases bad
          · next notMain => exact finish (fun h => absurd (by simp [h]) notMain) hr
        · next absent =>
          cases hr
          refine ⟨_, rfl, List.Subset.refl _, fun i fd eq f => ?_⟩
          cases eq
          exact absurd f (absent fd)
      · split at hr
        · obtain ⟨_, _, hr⟩ := except_bind hr
          cases hr
          exact ⟨_, rfl, List.Subset.refl _, fun _ _ eq => nomatch eq⟩
        · cases hr
          exact ⟨_, rfl, List.Subset.refl _, fun _ _ eq => nomatch eq⟩
    split at hr
    · obtain ⟨more, before, hr⟩ := except_bind hr
      obtain ⟨c, eq, sub, rest⟩ := key _ _ _ hr
      exact ⟨c, eq, List.Subset.trans (members before) sub, rest⟩
    · exact key _ _ _ hr

/-- A function of an accepted program has no missing return: the type
phase checks its whole body, and the end of the body is unreachable unless
the function returns nothing. -/
theorem accepted_fun_ends {prog : Program} (plain : PlainStructs prog) (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) (params : ∀ p ∈ fd.params, holdsPointer p.ty = false) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart prog fd .type) = .ok ((), st) ∧
      (st.live = true → fd.result = .noneType) := by
  obtain ⟨missing, abandoned, typed, flow⟩ := accepted_phases plain accepted
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r, ev, hc, recorded, -⟩ := checkTypes_fun typed found
  have notFound := ((ValidationPreservation.flow_iff prog false missing abandoned).mp flow).1 _
    (TempPrefixPreservation.free_action prog i fd found)
  have absent : r = none := by
    cases r with
    | none => rfl
    | some e =>
      have := List.find?_eq_none.mp notFound _ (recorded e rfl)
      simp at this
  obtain ⟨st, block, ends⟩ := (checkFun_parts (plain.notInstance _) (plain.available _ mem) hc).2 params
  exact ⟨st, block, ends absent⟩

/-- The `main` of an accepted program takes no parameters. -/
theorem accepted_main_params {prog : Program} (plain : PlainStructs prog) (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (found : findFun prog "main" = some fd) : fd.params = [] := by
  obtain ⟨missing, _, typed, -⟩ := accepted_phases plain accepted
  have found := findFun_declared (by decide +kernel) found
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have name : fd.name = "main" := eq_of_beq (List.find?_some (p := fun g : FunDecl => g.name == "main") found)
  obtain ⟨_, _, _, _, mainP⟩ := checkTypes_fun typed at_
  exact mainP name

end MojoGrimoire.Soundness
