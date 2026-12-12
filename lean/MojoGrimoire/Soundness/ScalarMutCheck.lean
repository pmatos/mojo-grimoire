import MojoGrimoire.Check.ListElementWrite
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

/-- At a call, each reference names one whole variable. Other bindings,
including a receiver under construction, are never resolved as references. -/
def CallShape (a : Access) : Prop :=
  (∀ os m sub tmp, a ≠ .alias os m sub tmp) ∨ ∃ y m sub, a = .alias [.var y] m sub false

/-- The call needs the full local classification only when forwarding
struct places or ruling out a mutable borrow of a read-only field.
During construction the scalar arguments instead carry their own
derivations, and never pass a field to a mutable parameter. -/
structure CallVars (prog : Program) (P : List (Name × Ty)) (vars : List VarState)
    (args : List Expr) (params : List Param) : Prop where
  shape : ∀ v ∈ vars, CallShape v.access
  varOrigins : RefFacts.VarOrigins vars
  fields : (∃ L R, LocalVars L R P vars) ∨ ∀ a prm, (a, prm) ∈ args.zip params →
    opArg prog P a = true ∧ (prm.conv = .mutable → ∀ q f, a ≠ .place (.field q f))

theorem LocalVars.calls {L R P vars prog args params} (locals : LocalVars L R P vars) :
    CallVars prog P vars args params :=
  ⟨fun _ mem => (locals.shape mem).imp_left ScalarAccess.notAlias, locals.varOrigins, .inl ⟨_, _, locals⟩⟩

/-- Among variables of such shapes, one that is not known to be no
reference is a reference into a whole variable. -/
theorem CallShape.aliasOf {vars : List VarState} {x : Name} (shapes : ∀ v ∈ vars, CallShape v.access)
    (plain : ¬ ScalarCheck.PlainVar vars x) :
    ∃ v, vars.find? (·.name == x) = some v ∧ ∃ y m sub, v.access = .alias [.var y] m sub false := by
  obtain ⟨v, found, notPlain⟩ : ∃ v, vars.find? (·.name == x) = some v ∧ ¬ (∀ os m sub tmp, v.access ≠ .alias os m sub tmp) :=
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
  apply Check.RefFacts.resolvePlace_plain
  intro v found
  have direct := plain v found
  cases h : v.access <;> simp
  exact direct _ _ _ _ h

/-- Recording a change of a scalar variable appends its shape to the
changes and changes nothing else, when every reference in scope points
into a whole variable. -/
theorem recordScalar {prog : Program} {s : Check.State} {x : Name}
    (whole : Check.RefFacts.VarOrigins s.vars) (plain : PlainVar s.vars x) :
    (changePlace prog (.var x)).run s = .ok ((), {s with changes := s.changes ++ [(x,[])]}) := by
  exact Check.changePlace_known (resolveScalar plain) (by rw [Check.shapeOf_var]; rfl)
    (Check.RefFacts.invalidatedBy_varOrigins _ _ whole)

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
    (shapes : ∀ v ∈ s.vars, CallShape v.access) (whole : Check.RefFacts.VarOrigins s.vars) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  by_cases plain : PlainVar s.vars x
  · exact changePlaceReads prog s x whole plain
  · intro c a s' ok
    obtain ⟨v, found, y, m, sub, access⟩ := CallShape.aliasOf shapes plain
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

/-- Each `mut` parameter receives a variable. -/
def PassedShapes (args : List Expr) (params : List Param) : Prop :=
  ∀ a prm, (a, prm) ∈ args.zip params →
    prm.conv = .mutable → ∃ x, a = .place (.var x)

theorem PassedShapes.tail {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes (a :: args) (prm :: params)) : PassedShapes args params :=
  fun b q mem => h b q (by simp [mem])

theorem PassedShapes.head {a : Expr} {args : List Expr} {prm : Param} {params : List Param}
    (h : PassedShapes (a :: args) (prm :: params)) :
    prm.conv = .mutable → ∃ x, a = .place (.var x) :=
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

/-- The locations include the variables passed `mut`, in order, each as
the variable it reaches. A borrowed struct may add a location. -/
theorem scalarLocationArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State}
    (fragment : OpFunctions prog) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (locationArgs prog params args) s (fun locs =>
        PassedShapes args params → (∀ v ∈ s.vars, CallShape v.access) →
          List.Sublist ((mutNames args params).map (mutLoc s.vars)) locs)
  | [], args, _, _ => by
    rw [Check.locationArgs_nil]
    exact CheckReads.pure _ fun _ _ => by cases args <;> exact .slnil
  | _ :: _, [], _, _ => by rw [Check.locationArgs_cons_nil]; exact CheckReads.pure _ (fun _ _ => .slnil)
  | prm :: prms, a :: rest, params, fields => by
    rw [Check.locationArgs_cons]
    apply CheckReads.bind (scalarLocationArgs fragment prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => fields b (.tail _ mem)))
    intro locs hlocs
    have ordinary (np : ∀ p, a ≠ .place p) : opArg prog P a = true :=
      (fields _ (.head _)).resolve_right fun ⟨p, eq⟩ => np p eq
    have notMut (h : prm.conv ≠ .mutable) : mutNames (a :: rest) (prm :: prms) = mutNames rest prms := by
      simp [mutNames, h]
    by_cases byValue : passedByValue prog prm = true
    · cases a with
      | transfer p => exact absurd rfl (opArg_not_transfer (ordinary (by simp)) p)
      | _ =>
        simp only [byValue, ite_true]
        have conv : prm.conv ≠ .mutable := fun isMut => by simp [Check.passedByValue_mutable prog isMut] at byValue
        exact CheckReads.pure _ fun h sh => by
          rw [notMut conv]
          exact hlocs h.tail sh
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
            apply CheckReads.bind (P := fun l => (∀ v ∈ s.vars, CallShape v.access) → l = mutLoc s.vars x)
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
                by_cases shaped : (∀ v ∈ s.vars, CallShape v.access)
                · obtain ⟨v, found, y, m, sub, access⟩ := CallShape.aliasOf shaped plain
                  exact CheckReads.ofRun (fun c => Check.RefFacts.passedPlace_refVar (s := {s with changes := c})
                    prog .mutable found access) fun _ => by simp [mutLoc, varRoot_alias found access rfl]
                · exact (passedPlaceReads prog s _ _).weaken fun _ _ sh => absurd sh shaped
            · rintro l hl
              exact CheckReads.pure _ fun h sh => by
                simp only [hl sh, mutNames, isMut, beq_self_eq_true, ite_true, List.cons_append,
                  List.nil_append, List.map_cons]
                exact (hlocs h.tail sh).cons_cons _
          · refine (intElemBoolReads prog p s).bind fun b _ => ?_
            cases b with
            | true =>
              rw [Bool.and_true, isMut]
              exact CheckReads.pure _ fun h _ => by
                obtain ⟨x, hx⟩ := h.head isMut
                exact absurd ⟨x, by injection hx⟩ isVar
            | false =>
              rw [Bool.and_false]
              exact CheckReads.bind (passedPlaceReads prog s _ p) fun _ _ => CheckReads.pure _ fun h _ => by
                obtain ⟨x, hx⟩ := h.head isMut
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
              rw [notMut isMut]
              exact (hlocs h.tail sh).cons _
      | transfer p => exact absurd rfl (opArg_not_transfer (ordinary (by simp)) p)
      | _ =>
        refine (nonPlaceLoc fragment (ordinary (by simp)) (by simp) _ _).weaken fun _ eq h sh => ?_
        rw [eq]
        simpa [mutNames] using hlocs h.tail sh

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
    rcases (params prm (.head _)).1 with h | h | h
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ fun shapes => by simpa using hps shapes.tail
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ fun shapes => by simpa using hps shapes.tail
    · rw [h]
      cases a with
      | place p =>
        exact CheckReads.pure _ fun shapes => by
          obtain ⟨x, hx⟩ := shapes.head h
          cases hx
          simp [mutNames, h, hps shapes.tail]
      | _ =>
        dsimp only
        rw [Check.possibleLocation_eq]
        first
          | exact CheckReads.pure _ fun shapes => absurd (shapes.head h) (by simp)
          | exact CheckReads.bind (scalarLocOfGet fragment (ordinary (by simp)) (by simp) _)
              fun _ hr => by
                rcases hr with rfl | rfl <;>
                  exact CheckReads.pure _ fun shapes => absurd (shapes.head h) (by simp)

end ScalarCheck

end MojoGrimoire.Soundness
