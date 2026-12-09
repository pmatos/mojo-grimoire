import MojoGrimoire.Check.KeepCompare

/-!
The steps of a call and of an operation that keep every variable record:
the checks of a place passed to a parameter, the reads of operands once
every operand is evaluated, the changes a call records, the locations it
passes and the events it records. Most of them read the state; the
others record changes, invalidate references or record instantiation
events.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 use
this module through the statement induction of
`MojoGrimoire.Check.KeepBlock`.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem requireMutable_readonly (p : Place) (fit : Fit) : ReadOnly (requireMutable p fit) := by
  unfold requireMutable
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact requireMutable_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireMutable_readonly _ _).observed)
theorem requireInPlace_readonly (f : Name) (args : List Expr) : ReadOnly (requireInPlace f args) := by
  unfold requireInPlace
  keep_steps

theorem rejectCalledVar_readonly (prog : Program) (f : Name) (typing : CheckM Unit) :
    ReadOnly (rejectCalledVar prog f typing) := by
  unfold rejectCalledVar
  keep_steps

theorem rejectFolded_readonly : ReadOnly rejectFolded := by
  unfold rejectFolded
  keep_steps

theorem refResult_readonly (prog : Program) (asRef : Bool) (sig : Signature) (args : List Expr) :
    ReadOnly (refResult prog asRef sig args) := by
  unfold refResult
  keep_steps

theorem passIntElem_readonly (prog : Program) (fit : Fit) (prm : Param) (p : Place) :
    ReadOnly (passIntElem prog fit prm p) := by
  unfold passIntElem
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact requireInPlace_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireInPlace_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact rejectCalledVar_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectCalledVar_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact rejectFolded_readonly)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectFolded_readonly).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact refResult_readonly _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (refResult_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact passIntElem_readonly _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passIntElem_readonly _ _ _ _).observed)
/-- Typing the arguments of a call ahead sets back the state it started from. -/
theorem typeFirst_readonly (prog : Program) (f : Name) (recv : CheckM Unit) (rest : List (Expr × CheckM Ty)) :
    ReadOnly (typeFirst prog f recv rest) := by
  intro s out a run
  unfold typeFirst at run
  obtain ⟨s0, mid, got, tail⟩ := bind_success run
  cases got
  dsimp only at tail
  split at tail
  · obtain ⟨_, _, _, last⟩ := bind_success tail
    cases last
    rfl
  · split at tail
    · obtain ⟨_, _, _, last⟩ := bind_success tail
      cases last
      rfl
    · cases tail
      rfl

/-- A probe that may type a method's receiver sets back the state it started from. -/
theorem returnsRef_readonly (prog : Program) (e : Expr) : ReadOnly (returnsRef prog e) := by
  unfold returnsRef
  split
  · keep_steps
  · intro s out a run
    obtain ⟨s0, mid, got, tail⟩ := bind_success run
    cases got
    obtain ⟨_, mid', _, tail⟩ := bind_success tail
    obtain ⟨_, mid'', set, last⟩ := bind_success tail
    cases set
    cases last
    rfl
  · keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact typeFirst_readonly _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (typeFirst_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact returnsRef_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (returnsRef_readonly _ _).observed)
mutual
theorem tempOrigin_readonly (prog : Program) (direct : Bool) : (e : Expr) → ReadOnly (tempOrigin prog direct e)
  | .call f args => by
    have h := fun os ps => tempArgs_readonly prog direct os ps args
    simp only [tempOrigin]
    keep_steps
    all_goals exact h _ _
  | .method p m args => by
    have h := fun os ps => tempArgs_readonly prog direct os ps args
    simp only [tempOrigin]
    keep_steps
    all_goals exact h _ _
  | .withDrops e .. => by simp only [tempOrigin]; exact tempOrigin_readonly prog direct e
  | .place _ | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. => by simp only [tempOrigin]; keep_steps

theorem tempArgs_readonly (prog : Program) (direct : Bool) (os : List Name) : (ps : List Param) →
    (args : List Expr) → ReadOnly (tempArgs prog direct os ps args)
  | prm :: prms, a :: args => by
    have ha := tempOrigin_readonly prog direct a
    have hs := tempArgs_readonly prog direct os prms args
    simp only [tempArgs]
    keep_steps
  | [], _ => by simp only [tempArgs]; exact Preserves.pure _
  | _ :: _, [] => by simp only [tempArgs]; exact Preserves.pure _
end

mutual
theorem lateLocs_readonly (prog : Program) : (e : Expr) → ReadOnly (lateLocs prog e)
  | .call f args => by
    have h := lateLocsList_readonly prog args
    simp only [lateLocs]
    keep_steps
  | .withDrops (.call f args) .. => by
    have h := lateLocsList_readonly prog args
    simp only [lateLocs]
    keep_steps
  | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops (.str _) .. | .withDrops (.place _) ..
  | .withDrops (.transfer _) .. | .withDrops (.copy _) .. | .withDrops (.method ..) ..
  | .withDrops (.unary ..) .. | .withDrops (.binary ..) .. | .withDrops (.list ..) ..
  | .withDrops (.listInit ..) .. | .withDrops (.withDrops ..) .. | .withDrops (.temp ..) ..
  | .place _ | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. => by simp only [lateLocs]; keep_steps

theorem lateLocsList_readonly (prog : Program) : (es : List Expr) → ReadOnly (lateLocsList prog es)
  | [] => by simp only [lateLocsList]; exact Preserves.pure _
  | e :: es => by
    have he := lateLocs_readonly prog e
    have hs := lateLocsList_readonly prog es
    simp only [lateLocsList]
    keep_steps
end

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact tempOrigin_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (tempOrigin_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact lateLocs_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (lateLocs_readonly _ _).observed)
theorem nestedLocs_readonly (prog : Program) (e : Expr) : ReadOnly (nestedLocs prog e) := by
  unfold nestedLocs
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact nestedLocs_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (nestedLocs_readonly _ _).observed)
mutual
theorem elemLocs_readonly (prog : Program) : (e : Expr) → ReadOnly (elemLocs prog e)
  | .list _ es => by
    have hs := elemLocsList_readonly prog es
    simp only [elemLocs]
    exact hs
  | .place _ | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method .. | .unary .. | .binary ..
  | .call .. | .listInit .. | .withDrops .. | .temp .. => by simp only [elemLocs]; keep_steps

theorem elemLocsList_readonly (prog : Program) : (es : List Expr) → ReadOnly (elemLocsList prog es)
  | [] => by simp only [elemLocsList]; exact Preserves.pure _
  | e :: es => by
    have he := elemLocs_readonly prog e
    have hs := elemLocsList_readonly prog es
    simp only [elemLocsList]
    keep_steps
end

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact elemLocs_readonly _ _)
theorem literalLocs_readonly (prog : Program) (e : Expr) : ReadOnly (literalLocs prog e) := by
  unfold literalLocs
  keep_steps

theorem recheckLocs_readonly (prog : Program) (ls : List (List Place × Nat)) :
    ReadOnly (recheckLocs prog ls) := by
  unfold recheckLocs
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact literalLocs_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (literalLocs_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recheckLocs_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckLocs_readonly _ _).observed)
theorem recheckPlaces_readonly (prog : Program) (es : List Expr) (ks : List Nat) :
    ReadOnly (recheckPlaces prog es ks) := by
  unfold recheckPlaces
  keep_steps

theorem recheckLiterals_readonly (prog : Program) : (es : List Expr) → (ks : List Nat) →
    ReadOnly (recheckLiterals prog es ks)
  | e :: es, k :: ks => by
    have hs := recheckLiterals_readonly prog es ks
    simp only [recheckLiterals]
    keep_steps
  | [], _ => by simp only [recheckLiterals]; exact Preserves.pure _
  | _ :: _, [] => by simp only [recheckLiterals]; exact Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recheckPlaces_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckPlaces_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recheckLiterals_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckLiterals_readonly _ _ _).observed)
theorem recheckArgs_readonly (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) :
    ReadOnly (recheckArgs prog args ls) := by
  rw [recheckArgs_eq]
  keep_steps

theorem recheckIntElemArgs_readonly (prog : Program) : (ps : List Param) → (args : List Expr) →
    (marks : List (List Place × Nat)) → ReadOnly (recheckIntElemArgs prog ps args marks)
  | prm :: prms, a :: args, (_, k) :: marks => by
    have hs := recheckIntElemArgs_readonly prog prms args marks
    simp only [recheckIntElemArgs]
    keep_steps
  | [], _, _ => by simp only [recheckIntElemArgs]; exact Preserves.pure _
  | _ :: _, [], _ => by simp only [recheckIntElemArgs]; exact Preserves.pure _
  | _ :: _, _ :: _, [] => by simp only [recheckIntElemArgs]; exact Preserves.pure _

theorem locationArgs_readonly (prog : Program) : (ps : List Param) → (args : List Expr) →
    ReadOnly (locationArgs prog ps args)
  | prm :: prms, a :: args => by
    have hs := locationArgs_readonly prog prms args
    simp only [locationArgs]
    keep_steps
  | [], _ => by simp only [locationArgs]; exact Preserves.pure _
  | _ :: _, [] => by simp only [locationArgs]; exact Preserves.pure _

theorem changedArgs_readonly (prog : Program) : (ps : List Param) → (args : List Expr) →
    ReadOnly (changedArgs prog ps args)
  | prm :: prms, a :: args => by
    have hs := changedArgs_readonly prog prms args
    simp only [changedArgs]
    keep_steps
  | [], _ => by simp only [changedArgs]; exact Preserves.pure _
  | _ :: _, [] => by simp only [changedArgs]; exact Preserves.pure _

theorem throughGetter_readonly (prog : Program) : (p : Place) → ReadOnly (throughGetter prog p)
  | .var _ => by simp only [throughGetter]; exact Preserves.pure _
  | .field p _ => by simp only [throughGetter]; exact throughGetter_readonly prog p
  | .transferred p => by simp only [throughGetter]; exact throughGetter_readonly prog p
  | .index p _ => by
    have h := throughGetter_readonly prog p
    simp only [throughGetter]
    keep_steps

theorem copiedValue_readonly (prog : Program) : (e : Expr) → ReadOnly (copiedValue prog e)
  | .withDrops e .. => by simp only [copiedValue]; exact copiedValue_readonly prog e
  | .place _ | .call .. | .method .. | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary ..
  | .binary .. | .list .. | .listInit .. | .temp .. => by simp only [copiedValue]; keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recheckArgs_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recheckIntElemArgs_readonly _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (recheckIntElemArgs_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact locationArgs_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locationArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact changedArgs_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (changedArgs_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact throughGetter_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (throughGetter_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact copiedValue_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (copiedValue_readonly _ _).observed)
theorem copyPlace_readonly (prog : Program) (p : Place) : ReadOnly (copyPlace prog p) := by
  unfold copyPlace
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact copyPlace_readonly _ _)

theorem passPlace_readonly (prog : Program) (fit : Fit) (callee : Name) (c : Conv) (t : Ty) (p : Place) :
    ReadOnly (passPlace prog fit callee c t p) := by
  unfold passPlace
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact passPlace_readonly _ _ _ _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passPlace_readonly _ _ _ _ _ _).observed)
theorem recordChange_vars (prog : Program) (p : Place) (apart : Bool) : SameVars (recordChange prog p apart) := by
  unfold recordChange
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact recordChange_vars _ _ _)

theorem changePlace_vars (prog : Program) (p : Place) : SameVars (changePlace prog p) :=
  recordChange_vars prog p false

theorem subscript_vars (prog : Program) (p : Place) (k : Nat) : SameVars (subscript prog p k) := by
  unfold subscript
  keep_steps

theorem instRecord_vars (e : InstEvent) : SameVars (instRecord e) := by
  intro s out a run
  unfold instRecord at run
  obtain ⟨s0, mid, got, tail⟩ := bind_success run
  cases got
  split at tail
  · split at tail
    · cases tail
    · cases tail
      rfl
  · split at tail
    · cases tail
      rfl
    · cases tail
      rfl

theorem instThrow_vars (err : CheckError) : SameVars (instThrow err) := by
  unfold instThrow instCheck
  keep_steps

theorem instCall_vars (prog : Program) (f : Name) : SameVars (instCall prog f) :=
  fun s out a run => congrArg (·.1) (inst_storage prog f s out a run)

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact changePlace_vars _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact subscript_vars _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instRecord_vars _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instThrow_vars _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact instCall_vars _ _)

end MojoGrimoire.Check.Untouched
