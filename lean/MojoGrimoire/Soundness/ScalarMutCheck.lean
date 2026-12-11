import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.StructReadCheck
import MojoGrimoire.Soundness.StructElab
import MojoGrimoire.Soundness.StructArgs
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Check.ArgCases
import MojoGrimoire.Check.ElaborationCallOrder
import MojoGrimoire.Check.ElementRead
import MojoGrimoire.Check.RefPassing

/-!
Validating the `mut` arguments of a call in a program of the
fragment. A `mut` argument is a variable, the only location a call
passes: an `Int` or a `Bool` passed `read` or `var` is copied. A
variable is passed as the variable it reaches: itself, or the variable
that a reference into a whole variable points into, so the check of the
call's exclusivity compares these variables only (`ScalarExclusive`).
Once the arguments are checked, the call
records each of them as changed, on the variable it reaches; every
reference bound with `ref` in the frame points into a whole variable, so
recording a change invalidates nothing, and no later check of a whole
variable finds it invalidated.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Among variables of such shapes, one that is not known to be no
reference is a reference into a whole variable. -/
theorem VarShape.aliasOf {vars : List VarState} {x : Name} (shapes : ∀ v ∈ vars, VarShape v.access)
    (plain : ¬ ScalarCheck.PlainVar vars x) :
    ∃ v, vars.find? (·.name == x) = some v ∧ ∃ y m sub, v.access = .alias [.var y] m sub false := by
  obtain ⟨v, found, notPlain⟩ : ∃ v, vars.find? (·.name == x) = some v ∧ ¬ ScalarAccess v.access :=
    Classical.byContradiction fun none => plain fun v seen =>
      Classical.byContradiction fun notPlain => none ⟨v, seen, notPlain⟩
  rcases shapes v (List.mem_of_find?_eq_some found) with access | ⟨y, m, sub, access⟩
  · exact absurd access notPlain
  · exact ⟨v, found, y, m, sub, access⟩

namespace ScalarCheck

/-- A variable that is no reference bound with `ref` is the one place it
may be. -/
theorem resolveScalar {vars : List VarState} {x : Name} (plain : PlainVar vars x) :
    resolvePlace vars (.var x) = [.var x] := by
  unfold resolvePlace
  cases found : vars.find? (·.name == (splitPlace (.var x)).1) with
  | none => rfl
  | some v =>
    obtain ⟨name, ty, access, rest⟩ := v
    have h := plain _ found
    cases access <;> first | rfl | (simp [ScalarAccess] at h)

/-- Recording a change of a scalar variable appends its shape to the
changes and changes nothing else, when every reference in scope points
into a whole variable. -/
theorem recordScalar {prog : Program} {s : Check.State} {x : Name}
    (whole : Check.RefFacts.VarOrigins s.vars) (plain : PlainVar s.vars x) :
    (changePlace prog (.var x)).run s = .ok ((), {s with changes := s.changes ++ [(x,[])]}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  unfold changePlace recordChange
  rw [bindOk _ get, resolveScalar plain]
  simp only [List.forIn_cons, List.forIn_nil, shapeOf, pure_bind, bind_assoc]
  rw [bindOk _ (Check.RefFacts.invalidatedBy_varOrigins prog (x,[]) whole)]
  change Except.ok (ε := CheckError) ((), {s with stale := union s.stale [], changes := s.changes ++ [(x,[])]}) = _
  simp [union]

/-- Recording a change of a scalar variable only reads the frame. -/
theorem changePlaceReads (prog : Program) (s : Check.State) (x : Name)
    (whole : Check.RefFacts.VarOrigins s.vars) (plain : PlainVar s.vars x) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  intro c a s' ok
  rw [recordScalar (s := {s with changes := c}) whole plain] at ok
  cases ok
  exact ⟨rfl, trivial⟩

/-- Recording a change of a variable of the fragment, no reference or a
reference into a whole variable, only reads the frame. -/
theorem changeVarReads (prog : Program) (s : Check.State) (x : Name)
    (shapes : ∀ v ∈ s.vars, VarShape v.access) (whole : Check.RefFacts.VarOrigins s.vars) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  by_cases plain : PlainVar s.vars x
  · exact changePlaceReads prog s x whole plain
  · intro c a s' ok
    obtain ⟨v, found, y, m, sub, access⟩ := VarShape.aliasOf shapes plain
    rw [Check.RefFacts.changePlace_refVar (s := {s with changes := c}) prog found access whole] at ok
    cases ok
    exact ⟨rfl, trivial⟩

/-- Requiring that a place may change only reads the frame. -/
theorem requireMutableReads (p : Place) (fit : Fit) (s : Check.State) :
    CheckReads (requireMutable p fit) s (fun _ => True) := by
  unfold requireMutable Check.lookup findVar
  apply CheckReads.bind (P := fun _ => True)
  · apply CheckReads.bind (P := fun _ => True)
    · exact CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ trivial
    · intro r _
      cases r <;> first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial
  · intro _ _
    split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.fail _

/-- In a program of the fragment, an argument that is no place is located
nowhere: at most a call that a local hides, which is not passed on
mutably. -/
theorem scalarLocOf {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {e : Expr} (h : opArg prog P e = true) (notPlace : ∀ p, e ≠ .place p) (st : Bool)
    (mutableOf : Place → CheckM Bool) :
    CheckReads (locOfAs prog st e mutableOf) s (fun r => r = none ∨ r = some ([], false)) := by
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, rfl⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · rw [Check.locOfAs_int]; exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_bool]; exact CheckReads.pure _ (.inl rfl)
  · exact absurd rfl (notPlace p)
  · rw [Check.locOfAs_call prog st f args mutableOf fun sig ok => fragment.noOrigins f sig callee ok]
    apply CheckReads.bind (findVarReads f s)
    intro r _
    split
    · exact CheckReads.pure _ (.inr rfl)
    · exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_unary]; exact CheckReads.pure _ (.inl rfl)
  · rw [Check.locOfAs_binary]; exact CheckReads.pure _ (.inl rfl)

/-- Locating an argument that is no place, from the state, finds at most a
call that a local hides, which is not passed on mutably. -/
theorem scalarLocOfGet {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {e : Expr} (h : opArg prog P e = true) (notPlace : ∀ p, e ≠ .place p) (mutableOf : Place → CheckM Bool) :
    CheckReads (do locOfAs prog (← get).strictOrigins e mutableOf) s
      (fun r => r = none ∨ r = some ([], false)) :=
  CheckReads.bindGet fun _ => scalarLocOf fragment h notPlace _ _

/-- The location a variable passed `mut` is: the variable it reaches in
`vars`, whole. -/
def mutLoc (vars : List VarState) (x : Name) : PassedLoc :=
  { conv := .mutable, place := .var x, places := [.var (varRoot vars x)],
    shapes := [some (varRoot vars x, [])] }

/-- The arguments of a call where its parameters take them: a variable for
each `mut` parameter, and no place for a struct parameter. -/
def PassedShapes (prog : Program) (args : List Expr) (params : List Param) : Prop :=
  ∀ a prm, (a, prm) ∈ args.zip params →
    (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ (structParam prog prm = true → ∀ p, a ≠ .place p)

theorem PassedShapes.tail {prog : Program} {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes prog (a :: args) (prm :: params)) : PassedShapes prog args params :=
  fun b q mem => h b q (by simp [mem])

theorem PassedShapes.head {prog : Program} {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes prog (a :: args) (prm :: params)) :
    (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ (structParam prog prm = true → ∀ p, a ≠ .place p) :=
  h a prm (by simp)

/-- An argument that is no place adds no location of its own. -/
theorem nonPlaceLoc {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    {a : Expr} (h : opArg prog P a = true) (notPlace : ∀ p, a ≠ .place p) (c : Conv)
    (rest : List PassedLoc) :
    CheckReads (do
      let some (o :: os, mutable) ← possibleLocation prog a | pure rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure ({ conv := c, place := o, places := o :: os, shapes,
              lent := c == .ref && mutable } :: rest)) s (· = rest) := by
  rw [Check.possibleLocation_eq]
  apply CheckReads.bind (scalarLocOfGet fragment h notPlace _)
  rintro _ (rfl | rfl) <;> exact CheckReads.pure _ rfl

/-- Deciding whether a place is the element of an `Int` reads the state. -/
theorem intElemBoolReads (prog : Program) (p : Place) (s : Check.State) :
    CheckReads (intElemBool prog p) s (fun _ => True) := by
  intro c a s' h
  obtain ⟨b, hb⟩ := Check.CallInput.intElemBool_readonly prog p {s with changes := c}
  rw [hb] at h
  cases h
  exact ⟨rfl, trivial⟩

/-- A read-only check reads the state. -/
theorem ofReadOnly {α : Type} {x : CheckM α} {s : Check.State}
    (ro : ∀ s out v, StateT.run x s = .ok (v, out) → out = s) :
    CheckReads x s (fun _ => True) := by
  intro c a s' h
  have eq : s' = {s with changes := c} := ro {s with changes := c} s' a h
  exact ⟨by rw [eq], trivial⟩

/-- Rejecting an element of an `Int` that a change invalidated reads the
state. -/
theorem recheckIntElemArgsReads (prog : Program) (s : Check.State) :
    ∀ (params : List Param) (args : List Expr) (marks : List (List Place × Nat)),
      CheckReads (recheckIntElemArgs prog params args marks) s (fun _ => True) := by
  intro params
  induction params with
  | nil =>
    intro args marks
    rw [Check.recheckIntElemArgs_params_nil]
    exact CheckReads.pure _ trivial
  | cons prm prms ih =>
    intro args marks
    cases args with
    | nil =>
      rw [Check.recheckIntElemArgs_args_nil]
      exact CheckReads.pure _ trivial
    | cons a args =>
      cases marks with
      | nil =>
        rw [Check.recheckIntElemArgs_marks_nil]
        exact CheckReads.pure _ trivial
      | cons mk marks =>
        obtain ⟨loc, k⟩ := mk
        cases a with
        | place p =>
          rw [Check.recheckIntElemArgs_place]
          by_cases isMut : prm.conv == .mutable
          · rw [ite_eq_left isMut]
            refine CheckReads.bind (intElemBoolReads prog p s) fun b _ => ?_
            by_cases hb : b = true
            · rw [ite_eq_left hb]
              refine CheckReads.bind (ofReadOnly (requireUnchanged_readonly prog p k)) fun _ _ =>
                ih args marks
            · rw [ite_eq_right hb]
              exact ih args marks
          · rw [ite_eq_right isMut]
            exact ih args marks
        | _ =>
          rw [Check.recheckIntElemArgs_other _ _ _ _ _ _ _ _ (by intro p hp; cases hp)]
          exact ih args marks
/-- The arguments of a call to a function with scalar and struct
parameters that are passed as locations, where the parameters take the
arguments, are the variables passed `mut`, each as the variable it
reaches. -/
theorem scalarLocationArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    (fragment : OpFunctions prog) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true) →
      CheckReads (locationArgs prog params args) s (fun locs =>
        PassedShapes prog args params → (∀ v ∈ s.vars, VarShape v.access) → locs = (mutNames args params).map (mutLoc s.vars))
  | [], _, _, _ => by
    rw [Check.locationArgs_nil]; exact CheckReads.pure _ (fun _ _ => by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _ => by rw [Check.locationArgs_cons_nil]; exact CheckReads.pure _ (fun _ _ => rfl)
  | prm :: prms, a :: rest, params, fields => by
    rw [Check.locationArgs_cons]
    apply CheckReads.bind (scalarLocationArgs fragment prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => fields b (.tail _ mem)))
    intro locs hlocs
    have notMut (h : prm.conv ≠ .mutable) : mutNames (a :: rest) (prm :: prms) = mutNames rest prms := by
      simp [mutNames, h]
    by_cases byValue : passedByValue prog prm = true
    · cases a with
      | transfer p => exact absurd rfl (opArg_not_transfer (fields _ (.head _)) p)
      | _ =>
        simp only [byValue, ite_true]
        have conv : prm.conv ≠ .mutable := fun isMut => by simp [Check.passedByValue_mutable prog isMut] at byValue
        exact CheckReads.pure _ fun h sh => by rw [hlocs h.tail sh, notMut conv]
    · simp only [byValue, Bool.false_eq_true, ite_false]
      cases a with
      | place p =>
        dsimp only
        by_cases isMut : prm.conv = .mutable
        · by_cases isVar : ∃ x, p = .var x
          · obtain ⟨x, rfl⟩ := isVar
            have shapes : ([Place.var x].mapM (placeShape prog) : CheckM _) = pure [some (x, [])] := by
              rw [List.mapM_cons, List.mapM_nil, Check.placeShape_eq, Check.shapeOf_var]
              funext st
              rfl
            simp only [Check.intElemBool_var, pure_bind, Bool.and_false, Bool.false_eq_true, ite_false]
            apply CheckReads.bind (P := fun l => (∀ v ∈ s.vars, VarShape v.access) → l = mutLoc s.vars x)
            · by_cases plain : PlainVar s.vars x
              · rw [Check.passedPlace_eq]
                apply CheckReads.bindGet
                intro c
                dsimp only
                rw [resolveScalar plain, shapes, pure_bind, isMut]
                apply CheckReads.bind (subscriptsReads _ _)
                intro _ _
                exact CheckReads.pure _ fun _ => by simp [mutLoc, PlainVar.root plain]
              · rw [isMut]
                by_cases shaped : (∀ v ∈ s.vars, VarShape v.access)
                · obtain ⟨v, found, y, m, sub, access⟩ := VarShape.aliasOf shaped plain
                  exact CheckReads.ofRun (fun c => Check.RefFacts.passedPlace_refVar (s := {s with changes := c})
                    prog .mutable found access) fun _ => by simp [mutLoc, varRoot_alias found access rfl]
                · exact (passedPlaceReads prog s _ _).weaken fun _ _ sh => absurd sh shaped
            · rintro l hl
              exact CheckReads.pure _ fun h sh => by simp [hl sh, hlocs h.tail sh, mutNames, isMut]
          · refine (intElemBoolReads prog p s).bind fun b _ => ?_
            cases b with
            | true =>
              rw [Bool.and_true, isMut]
              exact CheckReads.pure _ fun h sh => by
                have hn : mutNames (.place p :: rest) (prm :: prms) = mutNames rest prms := by
                  cases p with
                  | var y => exact absurd ⟨y, rfl⟩ isVar
                  | field q f | index q i | transferred q => simp [mutNames, isMut]
                rw [hn]
                exact hlocs h.tail sh
            | false =>
              rw [Bool.and_false]
              exact CheckReads.bind (passedPlaceReads prog s _ p) fun _ _ => CheckReads.pure _ fun h sh => by
                obtain ⟨x, hx⟩ := h.head.1 isMut
                exact absurd ⟨x, by injection hx⟩ isVar
        · have cond : (prm.conv == .mutable || prm.conv == .ref) = false := by
            rcases (params prm (.head _)).1 with h | h | h
            · rw [h]; rfl
            · rw [h]; rfl
            · exact absurd h isMut
          refine (intElemBoolReads prog p s).bind fun b _ => ?_
          cases b <;> rw [cond, Bool.false_and]
          all_goals
            exact CheckReads.bind (passedPlaceReads prog s _ p) fun _ _ => CheckReads.pure _ fun h sh => by
              rcases (params prm (.head _)).2 (by simpa using byValue) with m | param
              · exact absurd m isMut
              · exact absurd rfl (h.head.2 param p)
      | transfer p => exact absurd rfl (opArg_not_transfer (fields _ (.head _)) p)
      | _ =>
        refine (nonPlaceLoc fragment (fields _ (.head _)) (by simp) _ _).weaken fun _ eq h sh => ?_
        rw [eq, hlocs h.tail sh]
        simp [mutNames]

/-- The places among the arguments of a call to a function with scalar
and struct parameters that the call changes, where the parameters take
the arguments, are the variables passed `mut`: a struct parameter is
`read`. -/
theorem scalarChangedArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true) →
      CheckReads (changedArgs prog params args) s (fun ps =>
        PassedShapes prog args params → ps = (mutNames args params).map Place.var)
  | [], _, _, _ => by rw [Check.changedArgs_nil]; exact CheckReads.pure _ (fun _ => by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _ => by rw [Check.changedArgs_cons_nil]; exact CheckReads.pure _ (fun _ => rfl)
  | prm :: prms, a :: rest, params, fields => by
    rw [Check.changedArgs_cons]
    apply CheckReads.bind (scalarChangedArgs fragment prms rest (fun q mem => params q (.tail _ mem))
      (fun b mem => fields b (.tail _ mem)))
    intro ps hps
    rcases (params prm (.head _)).1 with h | h | h
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ fun shapes => by simpa using hps shapes.tail
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ fun shapes => by simpa using hps shapes.tail
    · rw [h]
      cases a with
      | place p =>
        exact CheckReads.pure _ fun shapes => by
          obtain ⟨x, hx⟩ := shapes.head.1 h
          cases hx
          simp [mutNames, h, hps shapes.tail]
      | _ =>
        dsimp only
        rw [Check.possibleLocation_eq]
        first
          | exact CheckReads.pure _ fun shapes => absurd ((PassedShapes.head shapes).1 h) (by simp)
          | exact CheckReads.bind (scalarLocOfGet fragment (fields _ (.head _)) (by simp) _)
              fun _ hr => by
                rcases hr with rfl | rfl <;>
                  exact CheckReads.pure _ fun shapes => absurd ((PassedShapes.head shapes).1 h) (by simp)

end ScalarCheck

end MojoGrimoire.Soundness
