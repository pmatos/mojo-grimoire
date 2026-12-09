import MojoGrimoire.Check.KeepVars

/-!
The probes that decide how an operand is checked read the state and leave
it whole, for every expression: its type from its form, its locations,
whether a reference it gives may point into a temporary, whether a call
reads it late, and the fits and conversions of a comparison.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 use
this module through the statement induction of
`MojoGrimoire.Check.KeepBlock`.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem findVar_readonly (x : Name) : ReadOnly (findVar x) := by
  unfold findVar
  exact Preserves.get.bind fun _ => Preserves.pure _

mutual
theorem formTy_readonly (prog : Program) : (e : Expr) → ReadOnly (operandTy.formTy prog e)
  | .binary op a b => by
    have ha := formTy_readonly prog a
    have hb := formTy_readonly prog b
    simp only [operandTy.formTy]
    keep_steps
    all_goals assumption
  | .list .unknown (e :: es) => by
    have he := formTy_readonly prog e
    have hs := fun u => sameTy_readonly prog u es
    simp only [operandTy.formTy]
    keep_steps
    all_goals first | exact he | exact hs _
  | .withDrops e .. => by simp only [operandTy.formTy]; exact formTy_readonly prog e
  | .list .unknown [] | .list .int [] | .list .int [_] | .list .int (_ :: _ :: _) | .list .bool _
  | .list .str _ | .list .noneType _ | .list (.struct _) _ | .list (.list _) _ | .list (.array ..) _
  | .int _ | .bool _ | .str _ | .place _ | .copy _ | .transfer _ | .call .. | .method .. | .unary ..
  | .listInit .. | .temp .. => by
    simp only [operandTy.formTy]
    keep_steps
    all_goals first | exact type_readonly prog _ | exact findVar_readonly _

theorem sameTy_readonly (prog : Program) (u : Option Ty) : (es : List Expr) →
    ReadOnly (operandTy.sameTy prog u es)
  | [] => Preserves.pure _
  | e :: es => by
    have he := formTy_readonly prog e
    have hs := sameTy_readonly prog u es
    simp only [operandTy.sameTy]
    keep_steps
    all_goals assumption
end

/-- The type of an operand from its form reads the state. -/
theorem operandTy_readonly (prog : Program) (e : Expr) : ReadOnly (operandTy prog e) := by
  unfold operandTy
  exact Preserves.tryCatch (formTy_readonly prog e) fun _ => Preserves.pure _

theorem placeMutable_readonly (p : Place) : ReadOnly (placeMutable p) :=
  Preserves.get.bind fun _ => Preserves.pure _

theorem passedMutable_readonly (p : Place) : ReadOnly (passedMutable p) :=
  (placeMutable_readonly p).bind fun _ => Preserves.pure _

theorem intElemBool_readonly' (prog : Program) (p : Place) : ReadOnly (intElemBool prog p) :=
  intElemBool_preserves prog p

mutual
theorem lateCall_readonly (prog : Program) : (e : Expr) → ReadOnly (lateCall prog e)
  | .call f args => by
    have h := fun os ps => lateArgs_readonly prog os ps args
    simp only [lateCall]
    keep_steps
    all_goals first | exact h _ _ | exact type_readonly prog _ | exact findVar_readonly _
  | .method p m args => by
    have h := fun os ps => lateArgs_readonly prog os ps args
    simp only [lateCall]
    keep_steps
    all_goals first | exact h _ _ | exact type_readonly prog _ | exact findVar_readonly _
  | .withDrops e .. => by simp only [lateCall]; exact lateCall_readonly prog e
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. => by simp only [lateCall]; exact Preserves.pure _

theorem lateArgs_readonly (prog : Program) (os : List Name) : (ps : List Param) → (args : List Expr) →
    ReadOnly (lateArgs prog os ps args)
  | prm :: prms, a :: args => by
    have ha := lateCall_readonly prog a
    have hs := lateArgs_readonly prog os prms args
    simp only [lateArgs]
    keep_steps
    all_goals assumption
  | [], _ => by simp only [lateArgs]; exact Preserves.pure _
  | _ :: _, [] => by simp only [lateArgs]; exact Preserves.pure _
end

mutual
theorem locOfAs_readonly (prog : Program) (strict : Bool) (mutableOf : Place → CheckM Bool)
    (probe : ∀ p, ReadOnly (mutableOf p)) : (e : Expr) → ReadOnly (locOfAs prog strict e mutableOf)
  | .withDrops e .. => by simp only [locOfAs]; exact locOfAs_readonly prog strict mutableOf probe e
  | .call f args => by
    have h := fun os ps => originsOf_readonly prog strict os ps args mutableOf probe
    simp only [locOfAs]
    keep_steps
    all_goals first | exact h _ _ | exact probe _ | exact type_readonly prog _ | exact findVar_readonly _
  | .method p m args => by
    have h := fun os ps => originsOf_readonly prog strict os ps args mutableOf probe
    simp only [locOfAs]
    keep_steps
    all_goals first | exact h _ _ | exact probe _ | exact type_readonly prog _ | exact findVar_readonly _
  | .place p => by
    simp only [locOfAs]
    keep_steps
    all_goals exact probe _
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. => by simp only [locOfAs]; exact Preserves.pure _

theorem originsOf_readonly (prog : Program) (strict : Bool) (os : List Name) : (ps : List Param) →
    (args : List Expr) → (mutableOf : Place → CheckM Bool) → (∀ p, ReadOnly (mutableOf p)) →
    ReadOnly (originsOf prog strict os ps args mutableOf)
  | prm :: prms, a :: args, mutableOf, probe => by
    have hs := originsOf_readonly prog strict os prms args mutableOf probe
    have ha := locOfAs_readonly prog strict mutableOf probe a
    have hl := lateCall_readonly prog a
    have hi := intElemBool_readonly' prog
    simp only [originsOf]
    keep_steps
    all_goals first | exact hs | exact ha | exact hl | exact hi _
  | [], _, _, _ => by simp only [originsOf]; exact Preserves.pure _
  | _ :: _, [], _, _ => by simp only [originsOf]; exact Preserves.pure _
end

theorem locOf_readonly (prog : Program) (e : Expr) : ReadOnly (locOf prog e) :=
  Preserves.get.bind fun _ => locOfAs_readonly prog _ _ passedMutable_readonly e

theorem possibleLocation_readonly (prog : Program) (e : Expr) : ReadOnly (possibleLocation prog e) :=
  Preserves.get.bind fun _ => locOfAs_readonly prog _ _ subscripts_readonly e

theorem locsOf_readonly (prog : Program) (e : Expr) : ReadOnly (locsOf prog e) :=
  (locOf_readonly prog e).bind fun _ => Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact readonly_lookup _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_lookup _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact findVar_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (findVar_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact type_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (type_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact intElemBool_preserves _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (intElemBool_preserves _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact throughTemp_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (throughTemp_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact read_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (read_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact requireUnchanged_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireUnchanged_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact readonly_expect _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_expect _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact readonly_implicit _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (readonly_implicit _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact passed_state _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passed_state _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact shapes_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (shapes_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact shape_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (shape_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact subscripts_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (subscripts_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact possibleLocation_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (possibleLocation_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact locsOf_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locsOf_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact locOf_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locOf_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact lateCall_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (lateCall_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact operandTy_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (operandTy_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact invalidated_readonly _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (invalidated_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact placeMutable_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (placeMutable_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact passedMutable_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (passedMutable_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact use_readonly _ _ _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (use_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact noOwn_readonly _)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (noOwn_readonly _).observed)

end MojoGrimoire.Check.Untouched
