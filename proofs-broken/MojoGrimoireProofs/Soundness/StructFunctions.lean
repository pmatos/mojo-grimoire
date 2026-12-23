import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Check.EnvCases

/-!
The original fieldwise fragment of functions with read-only struct parameters.
It admits scalar field reads and fieldwise constructions as arguments of
calls and of other such constructions. Its grammar is independent of the
internal proof grammar, which can gain new forms without widening this
fragment. Its expressions and arguments belong to the shared grammar.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace StructFunctions

theorem fieldRoot_eq : (p : Place) → fieldRoot p = placeRoot p
  | .field p _ => by simp only [fieldRoot, placeRoot, fieldRoot_eq p]
  | .var _ | .index .. | .transferred _ => rfl

theorem fieldPathTy_eq (prog : Program) (t : Ty) :
    (p : Place) → fieldPathTy prog t p = pathTy prog t p
  | .field p f => by
    simp only [fieldPathTy, pathTy, fieldPathTy_eq prog t p]
    cases pathTy prog t p with
    | none => rfl
    | some ty =>
      cases ty with
      | struct s =>
        cases found : findStruct prog s with
        | none => simp [found]
        | some sd =>
          simp only [found, Option.bind_some]
          apply Option.ext
          intro u
          exact Check.fieldTy_some.symm
      | _ => rfl
  | .var _ | .index .. | .transferred _ => rfl

theorem readsField_eq (prog : Program) (P : List (Name × Ty)) (p : Place) :
    readsField prog P p = fieldRead prog P p := by
  cases p <;> simp only [readsField, fieldRead, fieldRoot_eq, fieldPathTy_eq] <;> rfl

mutual
theorem fieldExpr_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → opExpr prog P e = true
  | .int _, _ | .bool _, _ => by simp [opExpr]
  | .place (.var _), h => by simpa only [fieldExpr, opExpr] using h
  | .place (.field p f), h => by
    simpa only [fieldExpr, opExpr, readsField_eq] using h
  | .place (.index ..), h | .place (.transferred _), h => by
    simp [fieldExpr, readsField] at h
  | .call f args, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨h.1, opActuals_of_args (fieldArgs_ops prog P args h.2) _⟩
  | .unary _ a, h => by
    simpa only [opExpr] using fieldExpr_ops prog P a (by simpa only [fieldExpr] using h)
  | .binary _ a b, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨fieldExpr_ops prog P a h.1, fieldExpr_ops prog P b h.2⟩
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h
  | .listInit .., h | .withDrops .., h | .temp .., h => by
    simp [fieldExpr] at h

theorem fieldArg_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldArg prog P e = true → opArg prog P e = true
  | .call f args, h => by
    by_cases ctor : construction prog f = true
    · simp only [fieldArg, ctor, ite_true, Bool.and_eq_true] at h
      have parts := ctor
      simp only [construction, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at parts
      obtain ⟨⟨len, method⟩, sd, found, ⟨⟨⟨field, init⟩, reg⟩, tys⟩⟩ := parts
      have cons : constructs prog f = true := by
        simp only [constructs, len, method, found, reg, init, field, Option.isNone_none,
          Option.any_some, Bool.true_and]
        exact tys
      have params : borrowParams prog f = [] := by simp [borrowParams, found, init]
      simp [opArg, cons, h.1, params, noElementMut, opActuals_nil, fieldArgs_ops prog P args h.2]
    · simp [fieldArg, ctor] at h
      exact opArg_of_expr (fieldExpr_ops prog P (.call f args) h)
  | .int _, h | .bool _, h | .str _, h | .place _, h | .transfer _, h | .copy _, h
  | .method .., h | .unary .., h | .binary .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h =>
    opArg_of_expr (fieldExpr_ops prog P _ (by simpa only [fieldArg] using h))

theorem fieldArgs_ops (prog : Program) (P : List (Name × Ty)) :
    (args : List Expr) → fieldArgs prog P args = true → opArgs prog P args = true
  | [], _ => by simp [opArgs]
  | a :: rest, h => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp only [opArgs, Bool.and_eq_true]
    exact ⟨fieldArg_ops prog P a h.1, fieldArgs_ops prog P rest h.2⟩
end

end StructFunctions

end MojoGrimoire.Soundness
