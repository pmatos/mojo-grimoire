import MojoGrimoire.Check.ElaborationDropLocs

/-!
A call of fit `.call` and the initialization of a list or an array
(`.init t`) accept every argument alike, and leave the same state (`checkArg_fits`, `checkArgs_fits`). The fit chooses only
the error of a misfit, but for a literal of a list or an array, which an
initialization checks as a literal of its type (`checkExprAs`) and a call
converts to its parameter's type: both check its elements the same way,
with the fit of their own (`typedArm_same`), so the two agree by a strong
induction on the size of the argument. So the type a list literal
argument that is not of `Int`s is given (`litTy`) is the type of the
literal as a value, but where the literal holds an empty literal and
fits no list (`litTy_same`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Two checks that agree agree the other way round. -/
theorem SameSuccess.symm {α : Type} {a b : CheckM α} (h : SameSuccess a b) : SameSuccess b a :=
  fun s => (h s).symm

/-- A check that agrees with one that fails fails. -/
theorem SameSuccess.err {α : Type} {a b : CheckM α} (h : SameSuccess a b) {s : State} {e : CheckError}
    (ran : a.run s = .error e) : ∃ e', b.run s = .error e' := by
  have eq := h s
  rw [ran] at eq
  cases hb : b.run s with
  | error e' => exact ⟨e',rfl⟩
  | ok v => rw [hb] at eq; cases eq

theorem SameSuccess.trans {α : Type} {a b c : CheckM α} (h : SameSuccess a b) (more : SameSuccess b c) :
    SameSuccess a c :=
  fun s => (h s).trans (more s)

/-- A check run with its typing first on a failure agrees with the check. -/
theorem typedFirst_same {α : Type} (typing : CheckM Unit) (check : CheckM α) :
    SameSuccess (typedFirst typing check) check := by
  intro s
  cases hc : check.run s with
  | ok v => unfold MojoGrimoire.Check.typedFirst; rw [catch_ok hc]
  | error e => obtain ⟨e',h⟩ := typedFirst_fails typing hc; rw [h]; rfl

theorem expectArg_fits (f f' : Fit) (a b : Ty) : SameSuccess (expectArg f a b) (expectArg f' a b) := by
  unfold expectArg
  split
  · exact SameSuccess.refl _
  · exact throw_same _ _

theorem passValue_fits (f f' : Fit) (callee : Name) (c : Conv) :
    SameSuccess (passValue f callee c) (passValue f' callee c) := by
  intro s
  unfold passValue
  dsimp only
  repeat' split
  all_goals rfl

theorem literalElem_fits (p : Program) (f f' : Fit) (t : Ty) (n : Nat) :
    SameSuccess (literalElem p f t n) (literalElem p f' t n) := by
  intro s
  unfold literalElem
  dsimp only
  repeat' split
  all_goals rfl

theorem requireMutable_fits (q : Place) (f f' : Fit) : SameSuccess (requireMutable q f) (requireMutable q f') := by
  unfold requireMutable
  exact SameSuccess.bind (SameSuccess.refl _) fun _ => by
    split <;> first | exact SameSuccess.refl _ | exact throw_same _ _

theorem passPlace_fits (p : Program) (f f' : Fit) (callee : Name) (c : Conv) (t : Ty) (q : Place) :
    SameSuccess (passPlace p f callee c t q) (passPlace p f' callee c t q) := by
  cases c with
  | read | ref => exact SameSuccess.bind (SameSuccess.refl _) fun u => expectArg_fits f f' t u
  | mutable =>
    exact SameSuccess.bind (SameSuccess.refl _) fun u =>
      SameSuccess.bind (expectArg_fits f f' t u) fun _ => requireMutable_fits q f f'
  | owned => exact SameSuccess.bind (SameSuccess.refl _) fun u => expectArg_fits f f' t u
  | out | deinit => exact SameSuccess.refl _

/-- Checking a value and then its type agrees with checking the value and
fitting the type it gives. -/
theorem resultCopyLast_same (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    SameSuccess (resultCopyLast e fit t check retry) (do let u ← check false; expectArg fit t u) := by
  intro s
  cases hc : (check false).run s with
  | error e0 =>
    obtain ⟨_,h⟩ := copyLast_fails e fit t check retry hc
    rw [h,StateT.run_bind,hc]; rfl
  | ok pair => rw [copyLast_ok e fit t check retry hc,bind_value hc]

theorem resultCopyLast_fits (e : Expr) (f f' : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool) :
    SameSuccess (resultCopyLast e f t check retry) (resultCopyLast e f' t check retry) :=
  SameSuccess.trans (resultCopyLast_same e f t check retry) (SameSuccess.trans
    (SameSuccess.bind (SameSuccess.refl _) fun u => expectArg_fits f f' t u)
    (SameSuccess.symm (resultCopyLast_same e f' t check retry)))

/-- Closes a goal `SameSuccess a b` where `a` and `b` differ only in the
errors they throw and in the fits of the checks they call. -/
macro "same_fits" : tactic => `(tactic| repeat' (first
  | with_reducible exact SameSuccess.refl _
  | exact throw_same _ _
  | exact expectArg_fits _ _ _ _
  | exact resultCopyLast_fits _ _ _ _ _ _
  | (refine SameSuccess.bind ?_ fun _ => ?_)
  | split
  | exact SameSuccess.refl _))

theorem passExprArg_fits (p : Program) (t : Ty) (callee : Name) (prm : Param) (e : Expr) (check : Bool → CheckM Ty)
    (mt : CheckM Unit) :
    SameSuccess (passExprArg p (.init t) callee prm e check mt) (passExprArg p .call callee prm e check mt) := by
  unfold passExprArg
  simp only [Bool.and_false,Bool.false_eq_true,ite_false]
  same_fits

/-- A branch followed by a check is a branch of the two checks. -/
theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : CheckM α) (f : α → CheckM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

/-- Whether `t` is the type of a list or an array. -/
def listTy : Ty → Bool
  | .list _ | .array .. => true
  | _ => false

/-- The type that the literal arm of `checkArg` gives a list literal
argument `.list t es` before fitting it to the parameter: the
parameter's type for a literal of `Int`s of any length but 1, once its
elements are checked; a misfit for a literal with no type that holds an
empty literal, where no list fits; the type of the literal as a value
when it is no typed list or array literal or the call initializes one;
and else the literal converted to its type, its elements checked as a
call's arguments. -/
def litTy (p : Program) (fit : Fit) (prm : Param) (load : ArgLoad) (t : Ty) (es : List Expr) : CheckM Ty :=
  if t == .int && es.length != 1 then do
    rejectIntElems p fit es (fun q _ => typePlace p q) (fun a _ => checkExprAs p false a)
    pure prm.ty
  else if t == .unknown && holdsEmpty (.list t es) && !listTy prm.ty then
    rejectAfter (typeArgs p es) (fit.misfit (CheckError.typeMismatch prm.ty t))
  else if !listTy t || fit matches .init _ then
    checkExprAs p false (.list t es) false none ((load matches .call) && prm.conv != .owned)
  else do
    let u ← literalElem p .call t es.length
    recheckLocs p (← checkArgs p .call (typeName t) .operand (es.map fun _ => ⟨.owned, "value", u⟩) es
      es.length es.length)
    finishGetterLoads p es .source t

/-- The literal arm of `checkArg`, with the type it gives (`litTy`). -/
theorem checkArg_list (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (t : Ty)
    (es : List Expr) :
    checkArg p fit callee prm load (.list t es) = (do
      passValue fit callee prm.conv
      let t' ← litTy p fit prm load t es
      expectArg fit prm.ty t'
      let k ← mark
      pure (← nestedLocs p (.list t es), k)) := by
  rw [checkArg.eq_def]
  dsimp only
  unfold litTy
  simp only [ite_bind',bind_assoc,pure_bind]
  rfl

/-- What the value arm of `checkArg` checks of a transfer `q^` passed
`mut`: `q` has an origin of its own and may be changed. -/
def mutableTransfer (p : Program) (e : Expr) : CheckM Unit := do
  if let .transfer q := e then
    requireOwnOrigin p q
    unless ← placeMutable q do throw (CheckError.transferFromBorrowed q)

/-- The check of a value argument `e`, by reference or not. -/
def argCheck (p : Program) (prm : Param) (load : ArgLoad) (e : Expr) (asRef : Bool) : CheckM Ty :=
  checkExprAs p asRef e (!(load matches .value)) none ((load matches .call) && prm.conv != .owned)

/-- The value arm of `checkArg`, for an argument that is neither a place
nor a list literal. -/
theorem checkArg_value (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) {e : Expr}
    (np : ∀ q, e ≠ .place q) (nl : ∀ t es, e ≠ .list t es) :
    checkArg p fit callee prm load e = passExprArg p fit callee prm e (argCheck p prm load e) (mutableTransfer p e) := by
  rw [checkArg.eq_def]
  split
  · exact absurd rfl (np _)
  · exact absurd rfl (nl _ _)
  · rfl

/-- The place arm of `checkArg`. -/
theorem checkArg_place (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (q : Place) :
    checkArg p fit callee prm load (.place q) = (do
      rejectIntElemArg p prm.conv q (checkIndices p q)
      checkIndices p q
      passPlace p fit callee prm.conv prm.ty q
      let k ← mark
      pure ([q],k)) := by
  rw [checkArg.eq_def]

/-- The check of a list literal that is not of `Int`s ignores how it is
reached. -/
theorem list_args (p : Program) (a : Bool) {t : Ty} (es : List Expr) (l : Bool) (tg : Option Place) (sa : Bool)
    (ht : t ≠ .int) : checkExprAs p a (.list t es) l tg sa = checkExprAs p false (.list t es) false none false := by
  by_cases unk : t = .unknown
  · subst unk
    cases es with
    | nil => rw [checkExprAs.eq_15,checkExprAs.eq_15]
    | cons e rest => rw [checkExprAs.eq_16,checkExprAs.eq_16]
  · rw [checkExprAs.eq_19 _ _ _ _ _ _ _ (fun h _ => unk h) (fun _ _ h _ => unk h) (fun _ h _ => ht h) ht,
      checkExprAs.eq_19 _ _ _ _ _ _ _ (fun h _ => unk h) (fun _ _ h _ => unk h) (fun _ h _ => ht h) ht]

/-- A literal of a list or an array, converted by a call to its
parameter's type, is checked as the literal of that type, once the
arguments of each are. -/
theorem typedArm_same (p : Program) {t : Ty} (tl : listTy t = true) (es : List Expr)
    (a l : Bool) (tg : Option Place) (sa : Bool)
    (ih : ∀ u, SameSuccess
      (checkArgs p (.init t) (typeName t) .operand (es.map fun _ => ⟨.owned,"value",u⟩) es es.length es.length)
      (checkArgs p .call (typeName t) .operand (es.map fun _ => ⟨.owned,"value",u⟩) es es.length es.length)) :
    SameSuccess (do
        let u ← literalElem p .call t es.length
        recheckLocs p (← checkArgs p .call (typeName t) .operand (es.map fun _ => ⟨.owned,"value",u⟩) es
          es.length es.length)
        finishGetterLoads p es .source t)
      (checkExprAs p a (.list t es) l tg sa) := by
  have ht : t ≠ .int := by intro h; subst h; simp [listTy] at tl
  have hu : t ≠ .unknown := by intro h; subst h; simp [listTy] at tl
  rw [checkExprAs.eq_19 _ _ _ _ _ _ _ (fun h _ => hu h) (fun _ _ h _ => hu h) (fun _ h _ => ht h) ht]
  refine SameSuccess.trans ?_ (SameSuccess.symm (typedFirst_same _ _))
  exact SameSuccess.bind (literalElem_fits p .call (.init t) t _) fun u =>
    SameSuccess.bind (SameSuccess.symm (ih u)) fun _ => SameSuccess.refl _

theorem litTy_fits (p : Program) (t : Ty) (prm : Param) (load : ArgLoad) (u : Ty) (es : List Expr)
    (ih : ∀ v, SameSuccess
      (checkArgs p (.init u) (typeName u) .operand (es.map fun _ => ⟨.owned,"value",v⟩) es es.length es.length)
      (checkArgs p .call (typeName u) .operand (es.map fun _ => ⟨.owned,"value",v⟩) es es.length es.length)) :
    SameSuccess (litTy p (.init t) prm load u es) (litTy p .call prm load u es) := by
  unfold litTy
  split
  · exact SameSuccess.bind (intElems_fits p _ _ es _ _) fun _ => SameSuccess.refl _
  split
  · exact SameSuccess.fails (rejectAfter_fails _ _) (rejectAfter_fails _ _)
  simp only [Bool.or_true,ite_true,Bool.or_false]
  by_cases tl : listTy u = true
  · simp only [tl,Bool.not_true,Bool.false_eq_true,ite_false]
    exact SameSuccess.symm (typedArm_same p tl es false false none _ ih)
  · simp only [tl,Bool.not_false,ite_true]
    exact SameSuccess.refl _

mutual
/-- An argument is accepted alike, and leaves the same state, by a call
and by the initialization of a list or an array. -/
theorem checkArg_fits (p : Program) (t : Ty) (callee : Name) (prm : Param) (load : ArgLoad) (e : Expr) :
    SameSuccess (checkArg p (.init t) callee prm load e) (checkArg p .call callee prm load e) := by
  by_cases pl : ∃ q, e = .place q
  · obtain ⟨q,rfl⟩ := pl
    rw [checkArg_place,checkArg_place]
    exact SameSuccess.bind (SameSuccess.refl _) fun _ => SameSuccess.bind (SameSuccess.refl _) fun _ =>
      SameSuccess.bind (passPlace_fits p _ _ callee prm.conv prm.ty q) fun _ => SameSuccess.refl _
  by_cases li : ∃ u es, e = .list u es
  · obtain ⟨u,es,rfl⟩ := li
    rw [checkArg_list,checkArg_list]
    exact SameSuccess.bind (passValue_fits _ _ callee prm.conv) fun _ =>
      SameSuccess.bind (litTy_fits p t prm load u es fun v => checkArgs_fits p u (typeName u) .operand _ es _ _)
        fun t' => SameSuccess.bind (expectArg_fits _ _ prm.ty t') fun _ => SameSuccess.refl _
  · rw [checkArg_value p _ callee prm load (fun q h => pl ⟨q,h⟩) (fun u es h => li ⟨u,es,h⟩),
      checkArg_value p _ callee prm load (fun q h => pl ⟨q,h⟩) (fun u es h => li ⟨u,es,h⟩)]
    exact passExprArg_fits p t callee prm e _ _
termination_by sizeOf e

/-- The arguments of a call are accepted alike by a call and by the
initialization of a list or an array. -/
theorem checkArgs_fits (p : Program) (t : Ty) (callee : Name) (load : ArgLoad) (prms : List Param) (es : List Expr)
    (n m : Nat) :
    SameSuccess (checkArgs p (.init t) callee load prms es n m) (checkArgs p .call callee load prms es n m) := by
  match prms, es with
  | [], [] => simp only [checkArgs]; exact SameSuccess.refl _
  | prm :: prms, e :: es =>
    simp only [checkArgs]
    exact SameSuccess.bind (checkArg_fits p t callee prm load e) fun _ =>
      SameSuccess.bind (checkArgs_fits p t callee load prms es n m) fun _ => SameSuccess.refl _
  | [], _ :: _ | _ :: _, [] => simp only [checkArgs]; exact throw_same _ _
termination_by sizeOf es
end

end MojoGrimoire.Check.TypeCleanup
