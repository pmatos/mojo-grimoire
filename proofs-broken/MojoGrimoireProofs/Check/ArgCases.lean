import MojoGrimoireProofs.Check.PlaceCases

/-!
What the checker does with an argument of a call, one case at a time:
whether its parameter takes it by value, how it is checked against the
parameter by its form, where it is located, which places the call
changes, and which places are read again once every argument is
evaluated. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem passPlace_read (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .read t p = (do expectArg fit t (← readPlace prog p)) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))

/-- A place passed to a parameter is checked by its indices, then, through
the element of an `Int` passed `mut` or `ref`, as the temporary the
compiler passes (`passIntElem`), and otherwise passed at the parameter's
convention and read from late as itself. -/
theorem checkArg_place (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (p : Place) :
    checkArg prog fit callee prm load (.place p) = (do
      checkIndices prog p
      if prm.conv == .mutable || prm.conv == .ref then do
        if ← intElemBool prog p then passIntElem prog fit prm p
        else do
          passPlace prog fit callee prm.conv prm.ty p
          pure ([p], ← mark)
      else do
        passPlace prog fit callee prm.conv prm.ty p
        pure ([p], ← mark)) := by
  first | (rw [checkArg, passPlaceArg]; done) | (rw [checkArg, passPlaceArg]; rfl) | (unfold checkArg passPlaceArg; rfl) | (rw [checkArg, passPlaceArg] <;> (intros; contradiction))

/-- A transfer `q^` passed to a call is checked as a transfer of `q`, and
passed `mut` it is a value that cannot change. -/
theorem checkArg_transfer (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad)
    (p : Place) :
    checkArg prog fit callee prm load (.transfer p) = (do
      if prm.conv == .out then throw (CheckError.invalidConvention callee)
      if prm.conv == .mutable then do
        requireOwnOrigin prog p
        unless ← placeMutable p do throw (CheckError.transferFromBorrowed p)
        throw (fit.misfit (temporaryPassedMut callee))
      requireOwnOrigin prog p
      checkIndices prog p
      expectArg fit prm.ty (← requireTransferable prog p)
      let k ← mark
      pure ([], k)) := by
  first | (rw [checkArg]; done) | (rw [checkArg]; rfl) | (unfold checkArg; rfl) | (rw [checkArg] <;> (intros; contradiction))

/-- An argument that is no place, no literal list and no transfer is checked
as an operand passed to its parameter. -/
theorem checkArg_operand (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {e : Expr}
    (notPlace : ∀ p, e ≠ .place p) (notList : ∀ t es, e ≠ .list t es) (notTransfer : ∀ p, e ≠ .transfer p) :
    checkArg prog fit callee prm load e =
      passExprArg prog fit callee prm e
        (checkExprAs prog · e (!(load matches .value)) none
          (load.borrowedBy prm))
        (pure ()) := by
  cases e <;> first
    | exact absurd rfl (notPlace _) | exact absurd rfl (notList _ _) | exact absurd rfl (notTransfer _)
    | (rw [checkArg.eq_def]; rfl)

/-- An operand passed to a parameter is checked as a value, with its late
places, when its parameter takes it by value or it is located nowhere,
and passed `mut` it is then rejected. An operand located somewhere and
passed by reference is checked where it is located, and passed `mut` it
must be a place that may change, before its type is matched. -/
theorem passExprArg_eq (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer : CheckM Unit) :
    passExprArg prog fit callee prm e check mutableTransfer = (do
      if e matches .str _ && fit matches .overload _ then
        throw (fit.misfit (CheckError.typeMismatch prm.ty .str))
      if prm.conv == .out then
        throw (CheckError.invalidConvention callee)
      match ← if passedByValue prog prm then pure none else locOf prog e with
      | some (os, mq) =>
        let t ← check true
        if prm.conv == .mutable && !mq then
          throw (fit.misfit (CheckError.immutablePlace (os.headD (.var callee))))
        expectArg fit prm.ty t
        pure (os, ← mark)
      | none =>
        if prm.conv == .mutable then
          mutableTransfer
          throw (notPlaceError prog fit callee e)
        resultCopyLast e fit prm.ty check (returnsRef prog e)
        let k ← mark
        pure (← lateLocs prog e, k)) := by
  unfold passExprArg; rfl


theorem passPlace_mutable (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .mutable t p = (do
      let u ← readPlace prog p
      requireMutable p fit
      expectArg fit t u) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))

/-- A place through the element of an `Int` passed `mut` or `ref` is read
as a temporary: initialized with the parameter's type, and mutable, and
read again late, only for a `mut` temporary. -/
theorem passIntElem_eq (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    passIntElem prog fit prm p = (do
      expectArg fit prm.ty (← readPlace prog p)
      if prm.conv == .mutable then do
        requireMutable p fit
        pure ([p], ← mark)
      else pure ([], ← mark)) := by
  unfold passIntElem; rfl

theorem possibleLocation_eq (prog : Program) (e : Expr) :
    possibleLocation prog e = (do locOfAs prog (← get).strictOrigins e subscriptsMutable) := by
  first | (rw [possibleLocation]; done) | (rw [possibleLocation]; rfl) | (unfold possibleLocation; rfl) | (rw [possibleLocation] <;> (intros; contradiction))

/-- The arguments passed as locations: each but one passed by value, a place
as the places it may be, and any other argument where it is located. A
transfer is the place it transfers, mutably when its parameter is `var`. -/
theorem locationArgs_cons (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr) :
    locationArgs prog (prm :: prms) (a :: args) = (do
      let rest ← locationArgs prog prms args
      if let .transfer p := a then
        let c := if prm.conv == .owned then .mutable else prm.conv
        return (← passedPlace prog c p) :: rest
      if passedByValue prog prm then return rest
      if let .place p := a then
        if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
        else return (← passedPlace prog prm.conv p) :: rest
      let some (o :: os, mutable) ← possibleLocation prog a | return rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure ({ conv := prm.conv, place := o, places := o :: os, shapes,
              lent := lentMutably prm.conv (o :: os) mutable } :: rest)) := by
  simp only [locationArgs]
  rfl

/-- A call changes the places passed `mut` and those passed `ref` that the
compiler may take as passed mutably, and where other arguments of such
parameters are located. -/
theorem changedArgs_cons (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr) :
    changedArgs prog (prm :: prms) (a :: args) = (do
      let rest ← changedArgs prog prms args
      match prm.conv, a with
      | .mutable, .place q => pure (q :: rest)
      | .ref, .place q => if ← subscriptsMutable q then pure (q :: rest) else pure rest
      | .mutable, a | .ref, a =>
        match ← possibleLocation prog a with
        | some (os, m) => pure (if prm.conv == .mutable || m then os ++ rest else rest)
        | none => pure rest
      | _, _ => pure rest) := by
  first | (rw [changedArgs]; done) | (rw [changedArgs]; rfl) | (unfold changedArgs; rfl) | (rw [changedArgs] <;> (intros; contradiction))

/-- A call that reads no getter late, and gives no view of a string, is
read late from where it is located. -/
theorem lateLocs_call (prog : Program) {f : Name} (args : List Expr) (h : lateGetter prog f = false)
    (noText : stringOp f = none) : lateLocs prog (.call f args) = locsOf prog (.call f args) := by
  have still (ps : List Place) : viewedLocs prog (.call f args) ps = pure ps := by
    unfold viewedLocs
    split <;> simp_all
  rw [lateLocs]; simp [h, still]

theorem lateLocs_place (prog : Program) (p : Place) : lateLocs prog (.place p) = pure [p] := by
  first | (rw [lateLocs]; done) | (rw [lateLocs]; rfl) | (unfold lateLocs; rfl) | (rw [lateLocs] <;> (intros; contradiction))

theorem lateLocs_int (prog : Program) (n : Int) : lateLocs prog (.int n) = locsOf prog (.int n) := by
  first | (rw [lateLocs]; done) | (rw [lateLocs]; rfl) | (unfold lateLocs; rfl) | (rw [lateLocs] <;> (intros; contradiction))
theorem lateLocs_bool (prog : Program) (b : Bool) : lateLocs prog (.bool b) = locsOf prog (.bool b) := by
  first | (rw [lateLocs]; done) | (rw [lateLocs]; rfl) | (unfold lateLocs; rfl) | (rw [lateLocs] <;> (intros; contradiction))
theorem lateLocs_unary (prog : Program) (op : UnOp) (a : Expr) :
    lateLocs prog (.unary op a) = locsOf prog (.unary op a) := by
  first | (rw [lateLocs]; done) | (rw [lateLocs]; rfl) | (unfold lateLocs; rfl) | (rw [lateLocs] <;> (intros; contradiction))
theorem lateLocs_binary (prog : Program) (op : BinOp) (a b : Expr) :
    lateLocs prog (.binary op a b) = locsOf prog (.binary op a b) := by
  first | (rw [lateLocs]; done) | (rw [lateLocs]; rfl) | (unfold lateLocs; rfl) | (rw [lateLocs] <;> (intros; contradiction))

theorem locsOf_eq (prog : Program) (e : Expr) : locsOf prog e = (do pure (((← locOf prog e).map (·.1)).getD [])) := by
  first | (rw [locsOf]; done) | (rw [locsOf]; rfl) | (unfold locsOf; rfl) | (rw [locsOf] <;> (intros; contradiction))

/-- Reading the places again reads each place of the first argument, and
requires it unchanged, then those of the rest. -/
theorem recheckLocs_cons (prog : Program) (ps : List Place) (k : Nat) (ls : List (List Place × Nat)) :
    recheckLocs prog ((ps, k) :: ls) = (do
      ps.forM fun p => do
        let _ ← readPlace prog p
        requireUnchanged prog p k
      recheckLocs prog ls) := by
  unfold recheckLocs; rfl

end MojoGrimoire.Check
