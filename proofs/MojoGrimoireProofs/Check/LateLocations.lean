import MojoGrimoireProofs.Check.PlaceCases

/-!
Which places an argument of a call is read again from once every argument is
evaluated, one form of argument at a time, and which arguments give a reference
or a copy. Proofs reach these functions through the lemmas here
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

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
