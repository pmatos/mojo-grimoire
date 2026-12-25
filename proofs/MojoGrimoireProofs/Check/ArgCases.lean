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

/-- A place passed to a parameter is checked by its indices, then matched
with the parameter at its convention, a match that waits for the
arguments after it. -/
theorem checkArg_place (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (p : Place)
    (rest : Option (CheckError → CheckM Unit)) :
    checkArg prog fit callee prm load (.place p) rest = (do
      checkIndices prog p
      deferMatch? rest (discard (typeArg prog (.place p))) (passPlaceArg prog fit callee prm p)) := by
  rw [checkArg]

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
      passTransferArg prog fit callee prm p (requireOwnOrigin prog p (typePlace prog p)) (checkIndices prog p) rest := by
  rw [checkArg]

/-- An argument that is no place, no literal list and no transfer is checked
as an operand passed to its parameter. -/
theorem checkArg_operand (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {e : Expr}
    (rest : Option (CheckError → CheckM Unit))
    (notPlace : ∀ p, e ≠ .place p) (notList : ∀ t es, e ≠ .list t es) (notTransfer : ∀ p, e ≠ .transfer p) :
    checkArg prog fit callee prm load e rest =
      passExprArg prog fit callee prm (passedArg prm e)
        (checkExprAs prog · (passedArg prm e) true none (load.borrowedBy prm))
        (pure ()) (discard (typeArg prog (passedArg prm e))) rest := by
  cases e <;> first
    | exact absurd rfl (notPlace _) | exact absurd rfl (notList _ _) | exact absurd rfl (notTransfer _)
    | rw [checkArg] <;> (intros; contradiction)

theorem passPlace_read (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .read t p = (do expectArg fit t (← readPassed prog callee p)) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))

theorem passPlace_owned (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .owned t p = (do expectArg fit t (← copyPlace prog p)) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))


theorem passPlace_mutable (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .mutable t p = (do
      let u ← readPassed prog callee p
      requireMutableArg prog p fit
      expectBound prog fit t u) := rfl

/-- A place through the element of an `Int` passed `mut` or `ref` is read
as a temporary: initialized with the parameter's type, and mutable, and
read again late, only for a `mut` temporary. -/
theorem passIntElem_eq (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    passIntElem prog fit prm p = (do
      let actual ← readPlace prog p
      if prm.conv == .mutable then do
        requireMutableArg prog p fit (expectArg fit prm.ty actual)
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

/-- The arguments passed as locations: each but one passed by value, a place
as the places it may be, and any other argument where it is located. A
transfer is the place it transfers, mutably when its parameter is `var`. -/
theorem locationArgs_cons (prog : Program) (prm : Param) (prms : List Param) (a : Expr) (args : List Expr)
    (plain : holdsPointer prm.ty = false) :
    locationArgs prog (prm :: prms) (a :: args) = (do
      let rest ← locationArgs prog prms args
      if let .transfer p := a then
        let c := if prm.conv == .owned then .mutable else prm.conv
        return (← passedPlace prog c p) :: rest
      if passedByValue prog prm && !isView prm.ty then return rest
      if let .place p := a then
        if (prm.conv == .mutable || prm.conv == .ref) && (← intElemBool prog p) then return rest
        let changes ← if isView prm.ty then do pure ((← locOf prog a).any (·.2)) else pure false
        return { ← passedPlace prog (viewConv prm changes) p with misfit := viewMisfit prm changes } :: rest
      if let .withDrops (.place p) _ _ _ := a then
        if ← intElemBool prog p then return rest
      let some (o :: os, changes) ← locOf prog a | return rest
      let shapes ← (o :: os).mapM (placeShape prog)
      pure ({ conv := viewConv prm changes, place := o, places := o :: os, shapes,
              misfit := viewMisfit prm changes } :: rest)) := by
  simp only [locationArgs, pointerLocs_plain prog plain, pure_bind, List.nil_append]
  rfl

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

theorem lateLocs_var (prog : Program) (x : Name) : lateLocs prog (.place (.var x)) = pure [.var x] := by
  rw [lateLocs]; intros; contradiction

theorem lateLocs_field (prog : Program) (q : Place) (f : Name) :
    lateLocs prog (.place (.field q f)) = pure [.field q f] := by
  rw [lateLocs]; intros; contradiction

/-- A subscript is read late as itself, and that of an `Int` also where its
index is. -/
theorem lateLocs_index (prog : Program) (q : Place) (i : Expr) :
    lateLocs prog (.place (.index q i)) = (do
      if ← intElemBool prog (.index q i) then
        pure (.index q i :: (← lateLocs prog i).filter (!dropCovered i ·))
      else pure [.index q i]) := by
  rw [lateLocs]

/-- A literal and an operator point into no place. -/
theorem lateLocs_int (prog : Program) (n : Int) : lateLocs prog (.int n) = pure [] := by
  rw [lateLocs, locsOf, originPlaces] <;> first | rfl | (intros; contradiction)
theorem lateLocs_bool (prog : Program) (b : Bool) : lateLocs prog (.bool b) = pure [] := by
  rw [lateLocs, locsOf, originPlaces] <;> first | rfl | (intros; contradiction)
theorem lateLocs_unary (prog : Program) (op : UnOp) (a : Expr) :
    lateLocs prog (.unary op a) = pure [] := by
  rw [lateLocs, locsOf, originPlaces] <;> first | rfl | (intros; contradiction)
theorem lateLocs_binary (prog : Program) (op : BinOp) (a b : Expr) :
    lateLocs prog (.binary op a b) = pure [] := by
  rw [lateLocs, locsOf, originPlaces] <;> first | rfl | (intros; contradiction)

/-- A call of a callee that returns no reference points into no place. -/
theorem locsOf_call (prog : Program) (f : Name) (args : List Expr)
    (noOrigin : ∀ sig, callSig prog f = .ok sig → sig.origin = none) :
    locsOf prog (.call f args) = (do
      if (← findVar f).isSome then return []
      pure []) := by
  rw [locsOf, originPlaces]
  cases h : callSig prog f with
  | error => rfl
  | ok sig =>
    have none := noOrigin sig h
    obtain ⟨_, _, _, o, _⟩ := sig
    cases none
    rfl

theorem recheckLocs_nil (prog : Program) : recheckLocs prog [] = pure () := by
  rw [recheckLocs]; rfl

/-- Reading the places again requires each place of the first argument
readable and unchanged, then those of the rest. -/
theorem recheckLocs_cons (prog : Program) (ps : List Place) (k : Nat) (ls : List (List Place × Nat)) :
    recheckLocs prog ((ps, k) :: ls) = (do
      ps.forM fun p => do
        requireReadable prog p
        requireUnchanged prog p k
      recheckLocs prog ls) := by
  unfold recheckLocs; rfl

theorem recheckPlaces_eq (prog : Program) (es : List Expr) (ks : List Nat) :
    recheckPlaces prog es ks = (do
      recheckLocs prog (← (es.zip ks).mapM fun (e, k) => do pure (← lateLocs prog e, k))) := by
  first | (rw [recheckPlaces]; done) | (rw [recheckPlaces]; rfl) | (unfold recheckPlaces; rfl) | (rw [recheckPlaces] <;> (intros; contradiction))

/-- An operand with no literal reads no literal again. -/
theorem recheckLiterals_cons (prog : Program) (e : Expr) (es : List Expr) (k : Nat) (ks : List Nat)
    (none : literalLocs prog e = pure []) : recheckLiterals prog (e :: es) (k :: ks) = recheckLiterals prog es ks := by
  rw [recheckLiterals, none, pure_bind, List.forIn_nil, pure_bind]

theorem recheckLiterals_cons_nil (prog : Program) (e : Expr) (es : List Expr) :
    recheckLiterals prog (e :: es) [] = pure () := by
  rw [recheckLiterals.eq_def]

theorem recheckLiterals_nil (prog : Program) (ks : List Nat) : recheckLiterals prog [] ks = pure () := by
  first | (rw [recheckLiterals.eq_def]; done) | (rw [recheckLiterals.eq_def]; rfl) | (unfold recheckLiterals; rfl) | (rw [recheckLiterals.eq_def] <;> (intros; contradiction))

/-- A literal, a place and an operator return no reference; a call returns
one when its signature has an origin. -/
theorem returnsRef_call (prog : Program) (f : Name) (args : List Expr) :
    returnsRef prog (.call f args) = pure ((callSig prog f).toOption.any (·.origin.isSome)) := by
  first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))
theorem returnsRef_int (prog : Program) (n : Int) : returnsRef prog (.int n) = pure false := by first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))
theorem returnsRef_bool (prog : Program) (b : Bool) : returnsRef prog (.bool b) = pure false := by first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))
theorem returnsRef_place (prog : Program) (p : Place) : returnsRef prog (.place p) = pure false := by first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))
theorem returnsRef_unary (prog : Program) (op : UnOp) (a : Expr) : returnsRef prog (.unary op a) = pure false := by
  first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))
theorem returnsRef_binary (prog : Program) (op : BinOp) (a b : Expr) :
    returnsRef prog (.binary op a b) = pure false := by first | (rw [returnsRef]; done) | (rw [returnsRef]; rfl) | (unfold returnsRef; rfl) | (rw [returnsRef] <;> (intros; contradiction))

/-- Checking a place as a value copies it, a call copies what it gives when
it returns a reference and no variable hides it, and a literal or an
operator copies nothing. -/
theorem copiedValue_place (prog : Program) (p : Place) : copiedValue prog (.place p) = pure true := by
  first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))
theorem copiedValue_call (prog : Program) (f : Name) (args : List Expr) :
    copiedValue prog (.call f args) = (do
      if (← findVar f).isSome then return false
      pure ((callSig prog f).toOption.any (·.origin.isSome))) := by
  first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))
theorem copiedValue_int (prog : Program) (n : Int) : copiedValue prog (.int n) = pure false := by first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))
theorem copiedValue_bool (prog : Program) (b : Bool) : copiedValue prog (.bool b) = pure false := by first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))
theorem copiedValue_unary (prog : Program) (op : UnOp) (a : Expr) : copiedValue prog (.unary op a) = pure false := by
  first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))
theorem copiedValue_binary (prog : Program) (op : BinOp) (a b : Expr) :
    copiedValue prog (.binary op a b) = pure false := by first | (rw [copiedValue]; done) | (rw [copiedValue]; rfl) | (unfold copiedValue; rfl) | (rw [copiedValue] <;> (intros; contradiction))

end MojoGrimoire.Check
