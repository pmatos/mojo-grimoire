import MojoGrimoireProofs.Check.LateLocations

/-!
What the checker does with an argument of a call, one case at a time:
whether its parameter takes it by value, how it is checked against the
parameter by its form, where it is located, and which places the call
changes. `LateLocations` has the places that are read again once every
argument is evaluated. Proofs reach these functions through the lemmas
here, and only these lemmas unfold them (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A place passed to a parameter is checked by its indices, then matched
with the parameter at its convention, a match that waits for the
arguments after it. An error in the indices of an element of a literal is
marked (`elementOwn`). -/
theorem checkArg_place (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (p : Place)
    (rest : Option (CheckError → CheckM Unit)) :
    checkArg prog fit callee prm load (.place p) rest = (do
      elementOwn callee load rest (checkIndices prog p (← lateLane prog prm p))
      deferMatch? rest (discard (typeArg prog (.place p))) (passPlaceArg prog fit callee prm p)) := by
  rw [checkArg]

/-- Only the index of an element passed `mut` waits for the call: any other place has its indices
checked where it stands. -/
theorem checkArg_placeNow (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (p : Place)
    (rest : Option (CheckError → CheckM Unit)) (now : (prm.conv == .mutable) = false ∨ ∀ q i, p ≠ .index q i) :
    checkArg prog fit callee prm load (.place p) rest = (do
      elementOwn callee load rest (checkIndices prog p)
      deferMatch? rest (discard (typeArg prog (.place p))) (passPlaceArg prog fit callee prm p)) := by
  have lane : lateLane prog prm p = pure false := by
    unfold lateLane
    cases conv : prm.conv == .mutable
    · rfl
    · rcases now with other | part
      · rw [conv] at other; cases other
      · cases p with
        | index q i => exact absurd rfl (part q i)
        | _ => rfl
  rw [checkArg_place, lane, pure_bind]

/-- A place passed `mut` or `ref` is, through the element of an `Int`, the
temporary the compiler passes, and otherwise bound at the parameter's
convention and read from late as itself. -/
theorem passPlaceArg_bound (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (bound : (prm.conv == .mutable || prm.conv == .ref) = true) :
    passPlaceArg prog fit callee prm p = (do
      if ← intElemBool prog p then
        let (ps, k) ← passIntElem prog fit prm p
        let .index _ i := p | pure (ps, k)
        pure (ps ++ (← lateLocs prog i).filter (!dropCovered i ·), k)
      else do
        passPlace prog fit callee prm.conv prm.ty p
        pure ([p], ← mark)) := by
  unfold passPlaceArg
  rw [ite_eq_left bound]
  cases p <;> rfl

/-- A place passed any other way is matched at the parameter's convention,
must be a literal's where the callee takes only one, and is read from late
as itself. -/
theorem passPlaceArg_value (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (value : (prm.conv == .mutable || prm.conv == .ref) = false) :
    passPlaceArg prog fit callee prm p = (do
      passPlace prog fit callee prm.conv prm.ty p
      if literalOnly callee prm then discard (staticArg callee prm (← placeTy prog p))
      pure (← lateLocs prog (.place p), ← mark)) := by
  unfold passPlaceArg
  rw [ite_eq_right (by rw [value]; exact Bool.false_ne_true)]

/-- A transfer `q^` passed to a call is checked as a transfer of `q`. -/
theorem checkArg_transfer (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    (p : Place) (rest : Option (CheckError → CheckM Unit)) :
    checkArg prog fit callee prm load (.transfer p) rest =
      passTransferArg prog fit callee prm p (elementOwn callee load rest (requireOwnOrigin prog p (typePlace prog p)))
        (elementOwn callee load rest (checkIndices prog p)) rest := by
  rw [checkArg]

/-- An argument that is no place, no literal list and no transfer is checked
as an operand passed to its parameter. The error of an element of a literal
is marked when it is one of its own expression (`ownValue`). -/
theorem checkArg_operand (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {e : Expr}
    (rest : Option (CheckError → CheckM Unit))
    (notPlace : ∀ p, e ≠ .place p) (notList : ∀ t es, e ≠ .list t es) (notTransfer : ∀ p, e ≠ .transfer p) :
    checkArg prog fit callee prm load e rest =
      passExprArg prog fit callee prm (passedArg prm e)
        (fun r => ownValue prog (isElement callee load rest) (passedArg prm e) r
          (checkExprAs prog r (passedArg prm e) true none (load.borrowedBy prm)))
        (pure ()) (discard (typeArg prog (passedArg prm e))) rest := by
  cases e <;> first
    | exact absurd rfl (notPlace _) | exact absurd rfl (notList _ _) | exact absurd rfl (notTransfer _)
    | rw [checkArg] <;> (intros; contradiction)

theorem passPlace_read (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .read t p = (do expectArg fit t (← readPassed prog callee p)) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))

theorem passPlace_owned (prog : Program) (fit : Fit) {callee : Name} (other : isCopyMaker callee = false) (t : Ty) (p : Place) :
    passPlace prog fit callee .owned t p = (do expectArg fit t (← copyPlace prog p)) := by
  rw [passPlace, other]; rfl

/-- A place bound to a parameter that takes no view is passed at its own type. -/
theorem shownAs_plain (prog : Program) {t : Ty} (noView : isView t = false) (plain : holdsPointer t = false)
    (u : Ty) (p : Place) : shownAs prog t u p = pure u := by
  have held : isHeldView t = false := by
    unfold isHeldView
    split
    · simp [holdsPointer] at plain
    · rfl
  simp only [shownAs, noView, held, Bool.false_and, Bool.false_eq_true, ite_false]

/-- A place passed to a `mut` parameter that takes no view must be one that
may change. -/
theorem passPlace_mutable (prog : Program) (fit : Fit) (callee : Name) {t : Ty} (noView : isView t = false)
    (plain : holdsPointer t = false) (p : Place) :
    passPlace prog fit callee .mutable t p = (do
      let u ← readPassed prog callee p
      requirePassedMut prog callee u p fit
      expectBound prog fit t u) := by
  simp only [passPlace, shownAs_plain prog noView plain, pure_bind]

/-- A value that is no view must be in a place that may change. -/
theorem requirePassedMut_plain (prog : Program) (callee : Name) {u : Ty} (noView : isView u = false) (p : Place)
    (fit : Fit) : requirePassedMut prog callee u p fit = (do
      let _ ← lookup (splitPlace p).1
      requireMutableArg prog p fit) := by
  simp only [requirePassedMut, noView, Bool.false_and, Bool.false_eq_true, ite_false]

/-- A place through the element of an `Int` passed `mut` or `ref` is read
as a temporary: initialized with the parameter's type, and read again late,
only for a `mut` temporary. -/
theorem passIntElem_eq (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    passIntElem prog fit prm p = (do
      let actual ← readPlace prog p
      if prm.conv == .mutable then do
        requireLane prog p fit (expectArg fit prm.ty actual)
        pure ([p], ← mark)
      else do
        expectArg fit prm.ty actual
        pure ([], ← mark)) := rfl

theorem locOf_eq (prog : Program) (e : Expr) : locOf prog e = (do locOfAs prog (← get).strictOrigins e passedMutable) := by
  first | (rw [locOf]; done) | (rw [locOf]; rfl) | (unfold locOf; rfl) | (rw [locOf] <;> (intros; contradiction))

/-- A literal and an operator are located nowhere. -/
theorem locOfAs_int (prog : Program) (st : Bool) (n : Int) (m : Place → CheckM Bool) :
    locOfAs prog st (.int n) m = pure none := by unfold locOfAs; rfl
theorem locOfAs_bool (prog : Program) (st : Bool) (b : Bool) (m : Place → CheckM Bool) :
    locOfAs prog st (.bool b) m = pure none := by unfold locOfAs; rfl
theorem locOfAs_unary (prog : Program) (st : Bool) (op : UnOp) (a : Expr) (m : Place → CheckM Bool) :
    locOfAs prog st (.unary op a) m = pure none := by unfold locOfAs; rfl
theorem locOfAs_binary (prog : Program) (st : Bool) (op : BinOp) (a b : Expr) (m : Place → CheckM Bool) :
    locOfAs prog st (.binary op a b) m = pure none := by unfold locOfAs; rfl

/-- A call of a callee that returns no reference is located nowhere, but a
call that a variable hides, which is located nowhere that may change. -/
theorem locOfAs_call (prog : Program) (st : Bool) (f : Name) (args : List Expr) (m : Place → CheckM Bool)
    (noOrigin : ∀ sig, callSig prog f = .ok sig → sig.origin = none) :
    locOfAs prog st (.call f args) m = (do
      pure (if (← findVar f).isSome then some ([], false) else none)) := by
  rw [locOfAs]
  cases h : callSig prog f with
  | error =>
    funext s; simp only [bind, StateT.bind]; congr 1; funext p; split <;> rfl
  | ok sig =>
    have none := noOrigin sig h
    obtain ⟨_, _, _, o, _⟩ := sig
    cases none
    funext s; simp only [bind, StateT.bind]; congr 1; funext p; split <;> rfl

theorem locationArgs_nil (prog : Program) (args : List Expr) : locationArgs prog [] args = pure [] := by
  first | (rw [locationArgs.eq_def]; done) | (rw [locationArgs.eq_def]; rfl) | (unfold locationArgs; rfl) | (rw [locationArgs.eq_def] <;> (intros; contradiction))

theorem locationArgs_cons_nil (prog : Program) (prm : Param) (prms : List Param) :
    locationArgs prog (prm :: prms) [] = pure [] := by
  first | (rw [locationArgs.eq_def]; done) | (rw [locationArgs.eq_def]; rfl) | (unfold locationArgs; rfl) | (rw [locationArgs.eq_def] <;> (intros; contradiction))

/-- A location passed to a parameter that takes no view, nor the texts that `join` joins, is no view. -/
theorem asView_plain {prm : Param} (noView : isView prm.ty = false) (own : (prm.name == joinedParam) = false) (l : PassedLoc) (vars : List VarState)
    (found : Option (List Place × Bool)) : l.asView prm vars found = { l with conv := prm.conv, misfit := none, param := prm.name } := by
  have conv (changes : Bool) : viewConv prm changes = prm.conv := by
    unfold viewConv
    rw [own, Bool.and_false, ite_eq_right Bool.false_ne_true]
    split
    · next h => rw [h] at noView; cases noView
    · rfl
  have fits (changes : Bool) : viewMisfit prm changes = none := by
    unfold viewMisfit
    split
    · next h => rw [h] at noView; cases noView
    · rfl
  simp only [PassedLoc.asView, conv, fits]

/-- A read of the state that nothing uses does nothing. -/
theorem get_skip {α : Type} (a : α) : (do let _ ← get; pure a : CheckM α) = pure a := rfl

/-- Such a place is passed as the places it may be, with the name of the parameter. -/
theorem passedPlace_asView (prog : Program) (prm : Param) (p : Place)
    (rest : List PassedLoc) : (do
      let l ← passedPlace prog prm.conv p
      pure ({ l with conv := prm.conv, misfit := none, param := prm.name } :: rest)) = (do
      pure ({ ← passedPlace prog prm.conv p with param := prm.name } :: rest)) := by
  unfold passedPlace
  simp only [bind_assoc]
  refine congrArg _ (funext fun s => ?_)
  split
  · simp only [bind_assoc]
    refine congrArg _ (funext fun shapes => ?_)
    split
    · rfl
    · simp only [bind_assoc]; rfl
  · simp only [bind_assoc]; rfl

/-- The arguments passed as locations: each but one passed by value, a place
as the places it may be, and any other argument where it is located. A
transfer is the place it transfers, mutably when its parameter is `var`. -/
theorem locationArgs_cons (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr)
    (noView : isView prm.ty = false) (own : (prm.name == joinedParam) = false) (plain : holdsPointer prm.ty = false) :
    locationArgs prog (prm :: prms) (a :: args) = (do
      let rest ← locationArgs prog prms args
      if let .transfer p := a then
        let c := if prm.conv == .owned || prm.conv == .deinit then .mutable else prm.conv
        return (← passedPlace prog c p) :: rest
      if passedByValue prog prm then return rest
      if let .place p := a then
        if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
        return { ← passedPlace prog prm.conv p with param := prm.name } :: rest
      if let .withDrops (.place p) _ _ _ := a then
        if ← intElemBool prog p then return rest
      let some (o :: os, _) ← locOf prog a | return rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure ({ conv := prm.conv, place := o, places := o :: os, shapes, param := prm.name } :: rest)) := by
  rw [locationArgs]
  simp only [pointerLocs_plain prog plain, pure_bind, List.nil_append, takesView, noView, own, Bool.or_false, Bool.not_false, Bool.and_true,
    Bool.false_eq_true, ite_false, asView_plain noView own, passedPlace_asView,
    get_skip]
  rfl

/-- The texts that `join` joins are passed as a view of the list that holds them, whatever the convention. -/
theorem locationArgs_joined (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr)
    (own : prm.name = joinedParam) (plain : holdsPointer prm.ty = false) :
    locationArgs prog (prm :: prms) (a :: args) = (do
      let rest ← locationArgs prog prms args
      if let .transfer p := a then
        let c := if prm.conv == .owned || prm.conv == .deinit then .mutable else prm.conv
        return (← passedPlace prog c p) :: rest
      if let .place p := a then
        if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
        let found ← (do pure ((← heldLoc prog p) <|> (← locOf prog a)))
        return (← passedPlace prog prm.conv p).asView prm (← get).vars found :: rest
      if let .withDrops (.place p) _ _ _ := a then
        if ← intElemBool prog p then return rest
      let found ← locOf prog a
      let some (o :: os, _) := found | return rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure (PassedLoc.asView { conv := prm.conv, place := o, places := o :: os, shapes } prm (← get).vars found :: rest)) := by
  rw [locationArgs]
  simp only [pointerLocs_plain prog plain, pure_bind, List.nil_append, takesView, own, beq_self_eq_true, Bool.or_true, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- A location passed `mut` to a parameter that takes no view stays one passed `mut`. -/
theorem asView_mutable {prm : Param} (noView : isView prm.ty = false) (isMut : prm.conv = .mutable) (l : PassedLoc)
    (vars : List VarState) (found : Option (List Place × Bool)) :
    l.asView prm vars found = { l with conv := .mutable, misfit := none, param := prm.name } := by
  have conv (changes : Bool) : viewConv prm changes = .mutable := by
    unfold viewConv
    split
    · rfl
    split
    · next h => rw [h] at noView; cases noView
    · exact isMut
  have fits (changes : Bool) : viewMisfit prm changes = none := by
    unfold viewMisfit
    split
    · next h => rw [h] at noView; cases noView
    · rfl
  simp only [PassedLoc.asView, conv, fits]

/-- A call with no parameters takes no argument. -/
theorem consumedArgs_nil (prms : List Param) : consumedArgs prms [] = [] := by
  cases prms <;> rfl

/-- The places a call's arguments transfer: the place of a `var` argument
that is a transfer, then those of the rest. -/
theorem consumedArgs_cons (prm : Param) (prms : List Param) (a : Expr) (args : List Expr) :
    consumedArgs (prm :: prms) (a :: args) =
      (match prm.conv, a with
        | .owned, .transfer p | .deinit, .transfer p => [p]
        | _, _ => []) ++ consumedArgs prms args := by
  rfl

theorem consumedArgs_of_noTransfer :
    ∀ (ps : List Param) (args : List Expr), (∀ a ∈ args, ∀ p, a ≠ .transfer p) → consumedArgs ps args = [] := by
  intro ps
  induction ps with
  | nil => intro args _; rfl
  | cons prm prms ih =>
    intro args h
    cases args with
    | nil => rfl
    | cons a rest =>
      have ha : ∀ p, a ≠ .transfer p := fun p => h a (by simp) p
      cases a <;> simp [consumedArgs, ha, ih rest (fun x hx => h x (by simp [hx]))]

theorem changedArgs_nil (prog : Program) (args : List Expr) : changedArgs prog [] args = pure [] := by
  first | (rw [changedArgs.eq_def]; done) | (rw [changedArgs.eq_def]; rfl) | (unfold changedArgs; rfl) | (rw [changedArgs.eq_def] <;> (intros; contradiction))

theorem changedArgs_cons_nil (prog : Program) (prm : Param) (prms : List Param) :
    changedArgs prog (prm :: prms) [] = pure [] := by
  first | (rw [changedArgs.eq_def]; done) | (rw [changedArgs.eq_def]; rfl) | (unfold changedArgs; rfl) | (rw [changedArgs.eq_def] <;> (intros; contradiction))

/-- A call changes the places passed `mut`, and where the other arguments
passed so point into. -/
theorem changedArgs_cons (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr) :
    changedArgs prog (prm :: prms) (a :: args) = (do
      let rest ← changedArgs prog prms args
      match prm.conv, a with
      | .mutable, .place q => pure (q :: rest)
      | .mutable, a => pure ((← originPlaces prog a) ++ rest)
      | _, _ => pure rest) := by
  rw [changedArgs]
  obtain ⟨c, _, _⟩ := prm
  cases c <;> cases a <;> rfl

end MojoGrimoire.Check
