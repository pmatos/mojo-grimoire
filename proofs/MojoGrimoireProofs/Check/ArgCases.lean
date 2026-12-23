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

theorem passPlace_owned (prog : Program) (fit : Fit) (callee : Name) (t : Ty) (p : Place) :
    passPlace prog fit callee .owned t p = (do expectArg fit t (← copyPlace prog p)) := by
  first | (rw [passPlace]; done) | (rw [passPlace]; rfl) | (unfold passPlace; rfl) | (rw [passPlace] <;> (intros; contradiction))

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

/-- A call that reads no getter late, and gives no view of a string, is
read late from where it is located. -/
theorem lateLocs_call (prog : Program) {f : Name} (args : List Expr) (h : lateGetter prog f = false)
    (noText : stringOp f = none) : lateLocs prog (.call f args) = locsOf prog (.call f args) := by
  have still (ps : List Place) : viewedLocs prog (.call f args) ps = pure ps := by
    unfold viewedLocs
    split <;> simp_all
  rw [lateLocs]; simp [h, still]

theorem recheckLocs_nil (prog : Program) : recheckLocs prog [] = pure () := by
  rw [recheckLocs]; rfl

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
