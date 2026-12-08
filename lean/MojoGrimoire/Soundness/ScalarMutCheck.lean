import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.StructReadCheck
import MojoGrimoire.Soundness.StructElab
import MojoGrimoire.Soundness.StructArgs
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Check.ArgCases
import MojoGrimoire.Check.ElaborationCallOrder
import MojoGrimoire.Check.ElementRead

/-!
Validating the `mut` arguments of a call in a program of the
fragment. A `mut` argument is a variable, the only location a call
passes: an `Int` or a `Bool` passed `read` or `var` is copied. The check
of the call's exclusivity then compares these variables only, and
succeeds only when they are pairwise distinct. Once the arguments are
checked, the call records each of them as changed; no reference is bound
with `ref` in the frame, so recording a change invalidates nothing, and
no later check of a whole variable finds it invalidated.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- A loop whose every step yields the state it is given is that state. -/
theorem forIn_yield {α β : Type} (xs : List α) (f : α → β → CheckM (ForInStep β))
    (skip : ∀ x ∈ xs, ∀ b, f x b = pure (.yield b)) (b : β) :
    forIn xs b f = pure b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, skip x (by simp), pure_bind]
    exact ih (fun y hy => skip y (by simp [hy])) b

/-- A variable that is no reference bound with `ref` is the one place it
may be. -/
theorem resolveScalar {vars : List VarState} {x : Name}
    (locals : ∀ v ∈ vars, ScalarAccess v.access) : resolvePlace vars (.var x) = [.var x] := by
  unfold resolvePlace
  cases found : vars.find? (·.name == (splitPlace (.var x)).1) with
  | none => rfl
  | some v =>
    obtain ⟨name, ty, access, rest⟩ := v
    have h := locals _ (List.mem_of_find?_eq_some found)
    cases access <;> first | rfl | (simp [ScalarAccess] at h)

/-- With no reference bound with `ref` in the frame, a change invalidates
none. -/
theorem invalidatedBy_scalar {prog : Program} {s : Check.State} (m : Shape)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) :
    (invalidatedBy prog m).run s = .ok ([], s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  unfold invalidatedBy
  rw [bindOk _ get]
  rw [forIn_yield s.vars _ (by
    intro v member acc
    rcases locals v member with h | h | h <;> rw [h] <;> rfl)]
  rfl

/-- Recording a change of a scalar variable appends its shape to the
changes and changes nothing else. -/
theorem recordScalar {prog : Program} {s : Check.State} {x : Name}
    (locals : ∀ u ∈ s.vars, ScalarAccess u.access) :
    (changePlace prog (.var x)).run s = .ok ((), {s with changes := s.changes ++ [(x,[])]}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  unfold changePlace recordChange
  rw [bindOk _ get, resolveScalar locals]
  simp only [List.forIn_cons, List.forIn_nil, shapeOf, pure_bind, bind_assoc]
  rw [bindOk _ (invalidatedBy_scalar (prog := prog) (x,[]) locals)]
  change Except.ok (ε := CheckError) ((), {s with stale := union s.stale [], changes := s.changes ++ [(x,[])]}) = _
  simp [union]

/-- Recording a change of a scalar variable only reads the frame. -/
theorem changePlaceReads (prog : Program) (s : Check.State) (x : Name)
    (locals : ∀ u ∈ s.vars, ScalarAccess u.access) :
    CheckReads (changePlace prog (.var x)) s (fun _ => True) := by
  intro c a s' ok
  rw [recordScalar (s := {s with changes := c}) locals] at ok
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
  rcases opArg_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, _, _, rfl, _⟩ | ⟨f, args, rfl, callee, -⟩ |
    ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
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

/-- The location a variable passed `mut` is: itself, of its own shape. -/
def mutLoc (x : Name) : PassedLoc :=
  { conv := .mutable, place := .var x, places := [.var x], shapes := [some (x, [])] }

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

/-- The step of the re-check of the arguments for a place argument: a
`mut` element of an `Int` must not have changed since its mark. -/
theorem recheckIntElemArgs_place (prog : Program) (prm : Param) (prms : List Param) (p : Place)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat)) :
    recheckIntElemArgs prog (prm :: prms) (.place p :: args) ((loc, k) :: marks) = (do
      if prm.conv == .mutable then
        if ← intElemBool prog p then requireUnchanged prog p k
      recheckIntElemArgs prog prms args marks) := by
  simp only [recheckIntElemArgs]

/-- The step of the re-check for an argument that is no place. -/
theorem recheckIntElemArgs_other (prog : Program) (prm : Param) (prms : List Param) (a : Expr)
    (loc : List Place) (k : Nat) (args : List Expr) (marks : List (List Place × Nat))
    (notPlace : ∀ p, a ≠ .place p) :
    recheckIntElemArgs prog (prm :: prms) (a :: args) ((loc, k) :: marks) =
      recheckIntElemArgs prog prms args marks := by
  cases a <;> first | exact absurd rfl (notPlace _) | (simp only [recheckIntElemArgs]; split <;> rfl)

/-- Rejecting an element of an `Int` that a change invalidated reads the
state. -/
theorem recheckIntElemArgsReads (prog : Program) (s : Check.State) :
    ∀ (params : List Param) (args : List Expr) (marks : List (List Place × Nat)),
      CheckReads (recheckIntElemArgs prog params args marks) s (fun _ => True) := by
  intro params
  induction params with
  | nil => intro args marks; simp only [recheckIntElemArgs]; exact CheckReads.pure _ trivial
  | cons prm prms ih =>
    intro args marks
    cases args with
    | nil => simp only [recheckIntElemArgs]; exact CheckReads.pure _ trivial
    | cons a args =>
      cases marks with
      | nil => simp only [recheckIntElemArgs]; exact CheckReads.pure _ trivial
      | cons mk marks =>
        obtain ⟨loc, k⟩ := mk
        cases a with
        | place p =>
          rw [recheckIntElemArgs_place]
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
          rw [recheckIntElemArgs_other _ _ _ _ _ _ _ _ (by intro p hp; cases hp)]
          exact ih args marks
/-- The arguments of a call to a function with scalar and struct
parameters that are passed as locations, where the parameters take the
arguments, are the variables passed `mut`. -/
theorem scalarLocationArgs {prog : Program} {P : List (Name × Ty)} {s : Check.State} (fragment : OpFunctions prog)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) :
    ∀ (params : List Param) (args : List Expr),
      (∀ prm ∈ params, ArgParam prog prm) →
      (∀ a ∈ args, opArg prog P a = true) →
      CheckReads (locationArgs prog params args) s (fun locs =>
        PassedShapes prog args params → locs = (mutNames args params).map mutLoc)
  | [], _, _, _ => by
    rw [Check.locationArgs_nil]; exact CheckReads.pure _ (fun _ => by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _ => by rw [Check.locationArgs_cons_nil]; exact CheckReads.pure _ (fun _ => rfl)
  | prm :: prms, a :: rest, params, fields => by
    rw [Check.locationArgs_cons]
    apply CheckReads.bind (scalarLocationArgs fragment locals prms rest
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
        exact CheckReads.pure _ fun h => by rw [hlocs h.tail, notMut conv]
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
            apply CheckReads.bind (P := fun l => l = mutLoc x)
            · rw [Check.passedPlace_eq]
              apply CheckReads.bindGet
              intro c
              dsimp only
              rw [resolveScalar locals, shapes, pure_bind, isMut]
              apply CheckReads.bind (subscriptsReads _ _)
              intro _ _
              exact CheckReads.pure _ rfl
            · rintro _ rfl
              exact CheckReads.pure _ fun h => by simp [hlocs h.tail, mutNames, isMut]
          · refine (intElemBoolReads prog p s).bind fun b _ => ?_
            cases b with
            | true =>
              rw [Bool.and_true, isMut]
              exact CheckReads.pure _ fun h => by
                have hn : mutNames (.place p :: rest) (prm :: prms) = mutNames rest prms := by
                  cases p with
                  | var y => exact absurd ⟨y, rfl⟩ isVar
                  | field q f | index q i | transferred q => simp [mutNames, isMut]
                rw [hn]
                exact hlocs h.tail
            | false =>
              rw [Bool.and_false]
              exact CheckReads.bind (passedPlaceReads prog s _ p) fun _ _ => CheckReads.pure _ fun h => by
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
            exact CheckReads.bind (passedPlaceReads prog s _ p) fun _ _ => CheckReads.pure _ fun h => by
              rcases (params prm (.head _)).2 (by simpa using byValue) with m | param
              · exact absurd m isMut
              · exact absurd rfl (h.head.2 param p)
      | transfer p => exact absurd rfl (opArg_not_transfer (fields _ (.head _)) p)
      | _ =>
        refine (nonPlaceLoc fragment (fields _ (.head _)) (by simp) _ _).weaken fun _ eq h => ?_
        rw [eq, hlocs h.tail]
        simp [mutNames]

/-- The check of exclusivity, of variables passed `mut` after those in
`seen`, succeeds only when they are pairwise distinct and none of them is
in `seen`. -/
theorem exclusiveGo (s : Check.State) :
    ∀ (xs ys : List Name), CheckReads (checkExclusive.go (xs.map mutLoc) (ys.map mutLoc)) s
      (fun _ => xs.Nodup ∧ ∀ x ∈ xs, x ∉ ys)
  | [], _ => by unfold checkExclusive.go; exact CheckReads.pure _ ⟨.nil, by simp⟩
  | x :: xs, ys => by
    rw [List.map_cons]
    unfold checkExclusive.go
    dsimp only
    split
    · exact CheckReads.bind (CheckReads.fail (post := fun _ => False) _) fun _ f => f.elim
    · rename_i h
      have away : x ∉ ys ∧ x ∉ xs := by
        simp [mutLoc, PassedLoc.located, clashes, shapesOverlap, PassedLoc.immutable] at h
        refine ⟨fun m => ?_, fun m => ?_⟩ <;> simp_all
      have rest := exclusiveGo s xs (x :: ys)
      rw [List.map_cons] at rest
      refine rest.weaken fun _ ⟨nodup, others⟩ => ⟨List.nodup_cons.mpr ⟨away.2, nodup⟩, ?_⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away.1
      · exact fun inYs => others z mem (.tail _ inYs)

/-- The check of exclusivity of the variables passed `mut` succeeds only
when they are pairwise distinct. -/
theorem exclusiveMut (s : Check.State) (xs : List Name) :
    CheckReads (checkExclusive (xs.map mutLoc)) s (fun _ => xs.Nodup) :=
  (exclusiveGo s xs []).weaken fun _ h => h.1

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
