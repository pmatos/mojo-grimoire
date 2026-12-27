import MojoGrimoireProofs.Soundness.ScalarLocCheck
import MojoGrimoireProofs.Check.BareLocations
import MojoGrimoireProofs.Check.ChangeRecords
import MojoGrimoireProofs.Check.KeepReads
import MojoGrimoireProofs.Check.LocationReads
import MojoGrimoireProofs.Soundness.ArgumentReads
import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.RefPassing

/-!
A `mut` argument is a variable, located at the whole variable it
reaches. Other locations can be interspersed, since a `read` parameter
can borrow an existing struct or one of its fields. Exclusivity still
requires distinct roots for the mutable arguments (`ScalarExclusive`).
Only the variables passed `mut` count as changes, each recorded on the
variable it reaches. Every reference bound with `ref` in the frame
points into a whole variable, so recording a change invalidates nothing.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- Checking again the elements that a call stores back reads the state. In
the fragment only an element of an `Int` is one. -/
theorem recheckIntElemArgsReads (prog : Program) {P : List (Name × Ty)} (s : Check.State) :
    ∀ (params : List Param) (args : List Expr) (marks : List (List Place × Nat)),
      (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (recheckIntElemArgs prog params args marks) s (fun _ => True)
  | [], args, marks, _ => by rw [Check.recheckIntElemArgs_params_nil]; exact CheckReads.pure _ trivial
  | _ :: _, [], marks, _ => by rw [Check.recheckIntElemArgs_args_nil]; exact CheckReads.pure _ trivial
  | _ :: _, _ :: _, [], _ => by rw [Check.recheckIntElemArgs_marks_nil]; exact CheckReads.pure _ trivial
  | prm :: prms, a :: args, (locs, k) :: marks, fields => by
    have later := recheckIntElemArgsReads prog (P := P) s prms args marks fun b mem => fields b (.tail _ mem)
    have back (p : Place) : CheckReads (recheckBack prog (.place p) locs k) s (fun _ => True) :=
      CheckReads.bind (CheckReads.ofReadOnly (Check.Untouched.requireMutable_readonly p .call) s) fun _ _ => CheckReads.forM (fun q =>
        CheckReads.bind (CheckReads.ofReadOnly (TypeCleanup.readable_readonly prog q) s) fun _ _ =>
          (CheckReads.ofReadOnly (Check.requireUnchanged_readonly prog q k) s).weaken fun _ _ => trivial) locs
    have stored : CheckReads (do if ← storedBack prog a then recheckBack prog a locs k) s (fun _ => True) := by
      by_cases place : ∃ p, a = .place p
      · obtain ⟨p, rfl⟩ := place
        refine CheckReads.bind (intElemBoolReads prog p s) fun b _ => ?_
        cases b
        · exact CheckReads.pure _ trivial
        · exact back p
      · have h := (fields a (.head _)).resolve_right place
        have none : storedBack prog a = pure false := by
          cases a with
          | call g as => simp [storedBack, (opArg_ordinary h).notLate prog]
          | withDrops inner pre early post => exact absurd rfl ((opArg_forms h).2.2.2.2.1 _ _ _ _)
          | place p => exact absurd ⟨p, rfl⟩ place
          | _ => rfl
        rw [none, pure_bind]
        exact CheckReads.pure _ trivial
    unfold recheckIntElemArgs
    split
    · intro c u out ok
      obtain ⟨b, s1, back, ok⟩ := Check.CallInput.bind_success ok
      have here := stored c
      cases b with
      | false =>
        refine later s1.changes u out ?_
        rw [← (here () s1 (by change ((storedBack prog a).run _ >>= _) = _; rw [back]; rfl)).1]
        exact ok
      | true =>
        obtain ⟨_, s2, again, ok⟩ := Check.CallInput.bind_success ok
        refine later s2.changes u out ?_
        rw [← (here () s2 (by change ((storedBack prog a).run _ >>= _) = _; rw [back]; exact again)).1]
        exact ok
    · exact later

/-- A variable passed `mut` is located at the variable it reaches. -/
theorem passedVar (prog : Program) (s : Check.State) (x : Name) (whole : Check.RefFacts.VarOrigins s.vars)
    (shapes : ∀ v ∈ s.vars, CallShape v.access) :
    CheckReads (Check.passedPlace prog .mutable (.var x)) s (· = mutLoc s.vars x) := by
  by_cases plain : PlainVar s.vars x
  · exact CheckReads.ofRun (fun c => Check.RefFacts.passedPlace_plainVar (s := {s with changes := c}) prog .mutable plain)
      (by simp [mutLoc, PlainVar.root plain])
  · obtain ⟨v, found, y, m, ss, access⟩ := CallShape.aliasOf shapes plain
    exact CheckReads.ofRun (fun c => Check.RefFacts.passedPlace_refVar (s := {s with changes := c})
      prog .mutable found access whole) (by simp [mutLoc, varRoot_alias found access rfl])

/-- The same holds of the argument that has the name which the texts of a `join` have. No program names a
parameter so, and it may only be located where another argument is not. -/
theorem joinedLocationArg {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {prm : Param} {prms : List Param} {a : Expr} {rest : List Expr} (param : ArgParam prog prm)
    (own : prm.name = joinedParam) (field : opArg prog P a = true ∨ ∃ p, a = .place p)
    (later : CheckReads (locationArgs prog prms rest) s (fun locs =>
      PassedShapes rest prms → (∀ v ∈ s.vars, CallShape v.access) → Check.RefFacts.VarOrigins s.vars →
        List.Sublist ((mutNames rest prms).map (mutLoc s.vars)) (locs.map PassedLoc.bare))) :
    CheckReads (locationArgs prog (prm :: prms) (a :: rest)) s (fun locs =>
      PassedShapes (a :: rest) (prm :: prms) → (∀ v ∈ s.vars, CallShape v.access) → Check.RefFacts.VarOrigins s.vars →
        List.Sublist ((mutNames (a :: rest) (prm :: prms)).map (mutLoc s.vars)) (locs.map PassedLoc.bare)) := by
  rw [Check.locationArgs_joined _ _ _ _ _ own param.2.2.2]
  apply CheckReads.bind later
  intro locs hlocs
  have notMut (h : prm.conv ≠ .mutable) : mutNames (a :: rest) (prm :: prms) = mutNames rest prms := by
    simp [mutNames, h]
  have held (p : Place) : CheckReads (heldLoc prog p) s (fun _ => True) := by
    unfold heldLoc
    refine (CheckReads.get s).bind fun _ _ => ?_
    split
    · exact CheckReads.ofReadOnly (locOf_readonly prog _) s
    · exact CheckReads.pure _ trivial
  by_cases place : ∃ p, a = .place p
  · obtain ⟨p, rfl⟩ := place
    dsimp only
    by_cases plainVar : prm.conv = .mutable ∧ ∃ x, p = .var x
    · obtain ⟨isMut, x, rfl⟩ := plainVar
      simp only [Check.intElemBool_var, Bool.and_false, Bool.false_eq_true, ite_false, pure_bind,
        Check.asView_mutable param.2.2.1 isMut]
      rw [isMut]
      refine CheckReads.bind (P := fun _ => True) (CheckReads.bind (held _) fun _ _ =>
        (CheckReads.ofReadOnly (locOf_readonly prog _) s).bind fun _ _ => CheckReads.pure _ trivial) fun _ _ => ?_
      by_cases shaped : (∀ v ∈ s.vars, CallShape v.access) ∧ Check.RefFacts.VarOrigins s.vars
      · refine CheckReads.bind (passedVar prog s x shaped.2 shaped.1) ?_
        rintro _ rfl
        refine CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ fun h sh wh => ?_
        simp only [mutNames, isMut, beq_self_eq_true, ite_true, List.cons_append, List.nil_append, List.map_cons]
        exact (hlocs h.tail sh wh).cons_cons _
      · exact CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog _ _) s) fun _ _ =>
          CheckReads.bind (CheckReads.get s) fun _ _ =>
          CheckReads.pure _ fun _ sh wh => absurd ⟨sh, wh⟩ shaped
    · have other : PassedShapes (.place p :: rest) (prm :: prms) → prm.conv ≠ .mutable := fun h isMut => by
        obtain ⟨x, hx⟩ := h.head isMut
        exact plainVar ⟨isMut, x, by injection hx⟩
      refine (intElemBoolReads prog p s).bind fun b _ => ?_
      split
      · exact CheckReads.pure _ fun h sh wh => by
          rw [notMut (other h)]
          exact hlocs h.tail sh wh
      · refine CheckReads.bind (P := fun _ => True) (CheckReads.bind (held _) fun _ _ =>
          (CheckReads.ofReadOnly (locOf_readonly prog _) s).bind fun _ _ => CheckReads.pure _ trivial) fun _ _ => ?_
        exact CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog _ p) s) fun _ _ =>
          CheckReads.bind (CheckReads.get s) fun _ _ =>
          CheckReads.pure _ fun h sh wh => by
            rw [notMut (other h)]
            exact (hlocs h.tail sh wh).cons _
  · have notPlace (p : Place) : a ≠ .place p := fun eq => place ⟨p, eq⟩
    have h := field.resolve_right place
    have forms := opArg_forms h
    have finish : PassedShapes (a :: rest) (prm :: prms) → (∀ v ∈ s.vars, CallShape v.access) →
        Check.RefFacts.VarOrigins s.vars → List.Sublist ((mutNames (a :: rest) (prm :: prms)).map (mutLoc s.vars)) (locs.map PassedLoc.bare) := by
      intro shaped sh wh
      rw [notMut fun isMut => by
        obtain ⟨x, eq⟩ := shaped.head isMut
        exact notPlace _ eq]
      exact hlocs shaped.tail sh wh
    cases a with
    | place p => exact absurd rfl (notPlace p)
    | transfer p => exact absurd rfl (forms.2.2.2.1 p)
    | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
    | _ =>
      dsimp only
      apply CheckReads.bind (scalarLocOf fragment h notPlace)
      rintro _ (rfl | rfl) <;> exact CheckReads.pure _ finish

/-- The locations include the variables passed `mut`, in order, each as
the variable it reaches, whatever its parameter is named. A borrowed struct may add a location. -/
theorem scalarLocationArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    (fragment : OpFunctions prog) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (locationArgs prog params args) s (fun locs =>
        PassedShapes args params → (∀ v ∈ s.vars, CallShape v.access) → Check.RefFacts.VarOrigins s.vars →
          List.Sublist ((mutNames args params).map (mutLoc s.vars)) (locs.map PassedLoc.bare))
  | [], args, _, _ => by
    rw [Check.locationArgs_nil]
    exact CheckReads.pure _ fun _ _ _ => by cases args <;> exact .slnil
  | _ :: _, [], _, _ => by rw [Check.locationArgs_cons_nil]; exact CheckReads.pure _ (fun _ _ _ => .slnil)
  | prm :: prms, a :: rest, params, fields => by
    cases own : prm.name == joinedParam
    case true =>
      exact joinedLocationArg fragment (params prm (.head _)) (eq_of_beq own) (fields a (.head _))
        (scalarLocationArgs fragment prms rest (fun q mem => params q (.tail _ mem)) (fun b mem => fields b (.tail _ mem)))
    rw [Check.locationArgs_cons _ _ _ _ _ (params prm (.head _)).2.2.1 own (params prm (.head _)).2.2.2]
    apply CheckReads.bind (scalarLocationArgs fragment prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => fields b (.tail _ mem)))
    intro locs hlocs
    obtain ⟨convs, -, noView, plainTy⟩ := params prm (.head _)
    have ordinary (np : ∀ p, a ≠ .place p) : opArg prog P a = true :=
      (fields _ (.head _)).resolve_right fun ⟨p, eq⟩ => np p eq
    have notMut (h : prm.conv ≠ .mutable) : mutNames (a :: rest) (prm :: prms) = mutNames rest prms := by
      simp [mutNames, h]
    by_cases place : ∃ p, a = .place p
    · obtain ⟨p, rfl⟩ := place
      dsimp only
      by_cases byValue : passedByValue prog prm = true
      · simp only [byValue, ite_true]
        have conv : prm.conv ≠ .mutable := fun isMut => by simp [Check.passedByValue_mutable prog isMut] at byValue
        exact CheckReads.pure _ fun h sh wh => by
          rw [notMut conv]
          exact hlocs h.tail sh wh
      · simp only [byValue, Bool.false_eq_true, ite_false]
        by_cases isMut : prm.conv = .mutable
        · by_cases isVar : ∃ x, p = .var x
          · obtain ⟨x, rfl⟩ := isVar
            simp only [Check.intElemBool_var, Bool.and_false, Bool.false_eq_true, ite_false, isMut, pure_bind]
            by_cases shaped : (∀ v ∈ s.vars, CallShape v.access) ∧ Check.RefFacts.VarOrigins s.vars
            · refine CheckReads.bind (passedVar prog s x shaped.2 shaped.1) ?_
              rintro _ rfl
              exact CheckReads.pure _ fun h sh wh => by
                simp only [mutNames, isMut, beq_self_eq_true, ite_true, List.cons_append, List.nil_append, List.map_cons]
                exact (hlocs h.tail sh wh).cons_cons _
            · exact CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog _ _) s) fun _ _ =>
                CheckReads.pure _ fun _ sh wh => absurd ⟨sh, wh⟩ shaped
          · refine (intElemBoolReads prog p s).bind fun b _ => ?_
            split
            · exact CheckReads.pure _ fun h _ _ => by
                obtain ⟨x, hx⟩ := h.head isMut
                exact absurd ⟨x, by injection hx⟩ isVar
            · exact CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog _ p) s) fun _ _ =>
                CheckReads.pure _ fun h _ _ => by
                  obtain ⟨x, hx⟩ := h.head isMut
                  exact absurd ⟨x, by injection hx⟩ isVar
        · refine (intElemBoolReads prog p s).bind fun b _ => ?_
          split
          · exact CheckReads.pure _ fun h sh wh => by
              rw [notMut isMut]
              exact hlocs h.tail sh wh
          · exact CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog _ p) s) fun _ _ =>
              CheckReads.pure _ fun h sh wh => by
                rw [notMut isMut]
                exact (hlocs h.tail sh wh).cons _
    · have notPlace (p : Place) : a ≠ .place p := fun eq => place ⟨p, eq⟩
      have h := ordinary notPlace
      have forms := opArg_forms h
      have same : PassedShapes (a :: rest) (prm :: prms) → mutNames (a :: rest) (prm :: prms) = mutNames rest prms := fun shaped =>
        notMut fun isMut => by
          obtain ⟨x, eq⟩ := shaped.head isMut
          exact notPlace _ eq
      have none := nonPlaceLoc (s := s) fragment h notPlace prm locs
      have finish : ∀ r, r = locs → PassedShapes (a :: rest) (prm :: prms) → (∀ v ∈ s.vars, CallShape v.access) →
          Check.RefFacts.VarOrigins s.vars → List.Sublist ((mutNames (a :: rest) (prm :: prms)).map (mutLoc s.vars)) (r.map PassedLoc.bare) := by
        rintro _ rfl shaped sh wh
        rw [same shaped]
        exact hlocs shaped.tail sh wh
      cases a with
      | place p => exact absurd rfl (notPlace p)
      | transfer p => exact absurd rfl (forms.2.2.2.1 p)
      | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
      | _ =>
        dsimp only
        split
        · exact CheckReads.pure _ (finish _ rfl)
        · exact none.weaken finish

/-- A call records exactly the variables passed `mut` as changes.
A borrowed struct is passed `read`. -/
theorem scalarChangedArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (changedArgs prog params args) s (fun ps =>
        PassedShapes args params → ps = (mutNames args params).map Place.var)
  | [], _, _, _ => by rw [Check.changedArgs_nil]; exact CheckReads.pure _ (fun _ => by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _ => by rw [Check.changedArgs_cons_nil]; exact CheckReads.pure _ (fun _ => rfl)
  | prm :: prms, a :: rest, params, fields => by
    rw [Check.changedArgs_cons]
    apply CheckReads.bind (scalarChangedArgs fragment prms rest (fun q mem => params q (.tail _ mem))
      (fun b mem => fields b (.tail _ mem)))
    intro ps hps
    have ordinary (np : ∀ p, a ≠ .place p) : opArg prog P a = true :=
      (fields _ (.head _)).resolve_right fun ⟨p, eq⟩ => np p eq
    by_cases h : prm.conv = .mutable
    · by_cases place : ∃ p, a = .place p
      · obtain ⟨p, rfl⟩ := place
        rw [h]
        exact CheckReads.pure _ fun shapes => by
          obtain ⟨x, hx⟩ := shapes.head h
          cases hx
          simp [mutNames, h, hps shapes.tail]
      · rw [h]
        have bad (shapes : PassedShapes (a :: rest) (prm :: prms)) : False := by
          obtain ⟨x, eq⟩ := shapes.head h
          exact place ⟨_, eq⟩
        split
        · exact CheckReads.pure _ fun shapes => (bad shapes).elim
        · exact CheckReads.bind (CheckReads.ofReadOnly (Check.originPlaces_readonly prog _) s) fun _ _ =>
            CheckReads.pure _ fun shapes => (bad shapes).elim
        · exact CheckReads.pure _ fun shapes => (bad shapes).elim
    · split
      · exact absurd ‹prm.conv = .mutable› h
      · exact absurd ‹prm.conv = .mutable› h
      · exact CheckReads.pure _ fun shapes => by simpa [mutNames, h] using hps shapes.tail

end ScalarCheck

end MojoGrimoire.Soundness
