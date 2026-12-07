import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping

/-!
Validating the `mut` arguments of a call in a program of scalar
functions. A `mut` argument is a variable, the only location a call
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

/-- No change of a place as a whole invalidates a whole variable: only a
place inside an element of a list can be invalidated. -/
theorem invalidates_var (m : Shape) (x : Name) : invalidates m (x, []) = false := by
  simp [invalidates]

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

/-- A variable that is no reference bound with `ref` is never invalidated
by the changes recorded after it was checked, however many there are. -/
theorem unchangedVar (prog : Program) (s : Check.State) (x : Name) (k : Nat)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) :
    CheckReads (requireUnchanged prog (.var x) k) s (fun _ => True) := by
  unfold requireUnchanged
  apply CheckReads.bindGet
  intro c
  dsimp only
  rw [resolveScalar locals]
  split
  · exact CheckReads.pure _ trivial
  · simp [List.forIn_cons, shapeOf, invalidates_var]
    exact CheckReads.pure _ trivial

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

/-- Whether a place may be changed through only reads the frame. -/
theorem subscriptsReads (p : Place) (s : Check.State) :
    CheckReads (subscriptsMutable p) s (fun _ => True) := by
  unfold subscriptsMutable mayChange findVar
  split
  · exact CheckReads.pure _ trivial
  · apply CheckReads.bind (P := fun _ => True)
    · exact CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ trivial
    · intro _ _
      exact CheckReads.pure _ trivial

/-- A variable passed to a `mut` parameter goes through no element of an
`Int`. -/
theorem rejectIntElem_var (prog : Program) (x : Name) :
    rejectIntElemArg prog .mutable (.var x) (pure ()) = pure () := by
  funext s
  rfl

/-- In a program of scalar functions, a scalar expression that is no
place is located nowhere: at most a call that a local hides, which is not
passed on mutably. -/
theorem scalarLocOf {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog) {e : Expr}
    (free : callsFree prog e = true) (scalar : scalarExpr e = true) (notPlace : ∀ p, e ≠ .place p) (st : Bool)
    (mutableOf : Place → CheckM Bool) :
    CheckReads (locOfAs prog st e mutableOf) s (fun r => r = none ∨ r = some ([], false)) := by
  cases e using scalarExpr_induct with
  | case1 | case2 | case5 | case6 => exact CheckReads.pure _ (.inl rfl)
  | case3 x => exact absurd rfl (notPlace _)
  | case4 f args =>
    unfold locOfAs findVar
    apply CheckReads.bind (P := fun _ => True)
    · exact CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ trivial
    · intro r _
      split
      · exact CheckReads.pure _ (.inr rfl)
      · cases h : callSig prog f with
        | error => exact CheckReads.pure _ (.inl rfl)
        | ok sig =>
          obtain ⟨fd, callee, rfl⟩ := fragment.signature (callsFree_call free).1 h
          simp only [funSig, callee.origin]
          exact CheckReads.pure _ (.inl rfl)
  | case7 _ other => simp [other] at scalar


/-- Locating a scalar expression that is no place, from the state, finds
at most a call that a local hides, which is not passed on mutably. -/
theorem scalarLocOfGet {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog) {e : Expr}
    (free : callsFree prog e = true) (scalar : scalarExpr e = true) (notPlace : ∀ p, e ≠ .place p) (mutableOf : Place → CheckM Bool) :
    CheckReads (do locOfAs prog (← get).strictOrigins e mutableOf) s
      (fun r => r = none ∨ r = some ([], false)) :=
  CheckReads.bindGet fun _ => scalarLocOf fragment free scalar notPlace _ _
/-- The location a variable passed `mut` is: itself, of its own shape. -/
def mutLoc (x : Name) : PassedLoc :=
  { conv := .mutable, place := .var x, places := [.var x], shapes := [some (x, [])] }

/-- The arguments of a call to a function with scalar parameters that are
passed as locations are the variables passed `mut`. -/
theorem scalarLocationArgs {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      (∀ a ∈ args, scalarExpr a = true) → (∀ a ∈ args, callsFree prog a = true) →
      CheckReads (locationArgs prog params args) s (· = (mutNames args params).map mutLoc)
  | [], _, _, _, _ => by rw [locationArgs.eq_def]; exact CheckReads.pure _ (by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _, _ => by rw [locationArgs.eq_def]; exact CheckReads.pure _ rfl
  | prm :: prms, a :: rest, params, scalar, free => by
    rw [locationArgs]
    apply CheckReads.bind (scalarLocationArgs fragment locals prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => scalar b (.tail _ mem))
      (fun b mem => free b (.tail _ mem)))
    rintro _ rfl
    have param := params prm (.head _)
    by_cases isMut : prm.conv = .mutable
    · simp only [passedByValue_scalar param, isMut, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ite_false, mutNames, ite_true]
      cases a with
      | place p =>
        obtain ⟨x, rfl⟩ := scalarPlace_var (scalar _ (.head _))
        dsimp only
        have shapes : ([Place.var x].mapM (placeShape prog) : CheckM _) = pure [some (x, [])] := by
          funext st
          rfl
        apply CheckReads.bind (P := fun l => l = mutLoc x)
        · unfold passedPlace
          apply CheckReads.bindGet
          intro c
          dsimp only
          rw [resolveScalar locals, shapes, pure_bind]
          apply CheckReads.bind (subscriptsReads _ _)
          intro _ _
          exact CheckReads.pure _ rfl
        · rintro _ rfl
          exact CheckReads.pure _ rfl
      | _ =>
        dsimp only
        unfold possibleLocation
        first
          | exact CheckReads.bindGet fun _ => CheckReads.pure _ (by simp)
          | exact CheckReads.bind
              (scalarLocOfGet fragment (free _ (.head _)) (scalar _ (.head _)) (by simp) _)
              fun _ h => by rcases h with rfl | rfl <;> exact CheckReads.pure _ (by simp)
    · simp only [passedByValue_byValue param isMut, ite_true, mutNames,
        show (prm.conv == .mutable) = false from by simpa using isMut, Bool.false_eq_true, ite_false,
        List.nil_append]
      exact CheckReads.pure _ rfl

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
parameters that the call changes are the variables passed `mut`. -/
theorem scalarChangedArgs {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog) :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      (∀ a ∈ args, scalarExpr a = true) → (∀ a ∈ args, callsFree prog a = true) →
      CheckReads (changedArgs prog params args) s (· = (mutNames args params).map Place.var)
  | [], _, _, _, _ => by rw [changedArgs.eq_def]; exact CheckReads.pure _ (by cases ‹List Expr› <;> rfl)
  | _ :: _, [], _, _, _ => by rw [changedArgs.eq_def]; exact CheckReads.pure _ rfl
  | prm :: prms, a :: rest, params, scalar, free => by
    rw [changedArgs]
    apply CheckReads.bind (scalarChangedArgs fragment prms rest (fun q mem => params q (.tail _ mem))
      (fun b mem => scalar b (.tail _ mem)) (fun b mem => free b (.tail _ mem)))
    rintro _ rfl
    rcases (scalarParam_parts (params prm (.head _))).1 with h | h | h
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ rfl
    · rw [h]; simp only [mutNames, h]; exact CheckReads.pure _ rfl
    · rw [h]
      simp only [mutNames, h, beq_self_eq_true, ite_true, List.map_append]
      cases a with
      | place p =>
        obtain ⟨x, rfl⟩ := scalarPlace_var (scalar _ (.head _))
        exact CheckReads.pure _ rfl
      | _ =>
        dsimp only
        unfold locOf
        first
          | exact CheckReads.pure _ (by simp)
          | exact CheckReads.bind
              (scalarLocOfGet fragment (free _ (.head _)) (scalar _ (.head _)) (by simp) _)
              fun _ h => by rcases h with rfl | rfl <;> exact CheckReads.pure _ (by simp)

end ScalarCheck

end MojoGrimoire.Soundness
