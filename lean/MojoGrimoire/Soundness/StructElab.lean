import MojoGrimoire.Soundness.StructGrammar
import MojoGrimoire.Soundness.ScalarElab

/-!
Elaboration leaves the expressions of the struct fragment as they are,
in a function that owns no slot to destroy. A read of a field of a struct
variable is a place of fields, with no index, so it has no temporary to
name and no value to destroy inside it. A construction, like a call of a
function of the fragment, returns a value, never a reference, and reads no
getter late.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporaries keeps a place of fields. -/
theorem tempPlace_fields (prog : Program) (env : TyEnv) (acc : Temps) {x : Name} :
    ∀ {p : Place} {steps : List Interp.Step}, fieldSteps p = some (x, steps) → tempPlace prog env acc p = (p, acc)
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp [tempPlace, tempPlace_fields prog env acc hq]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Elaborating a place of fields keeps it, and destroys nothing at it. -/
theorem elabPlace_fields (ctx : Ctx) (after : List Place) (defer : Bool) {x : Name} :
    ∀ {p : Place} {steps : List Interp.Step}, fieldSteps p = some (x, steps) → elabPlace ctx p after defer = (p, [])
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    simp [elabPlace, elabPlace_fields ctx after false hq]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Every call that the fragment admits returns a value, not a reference:
a call of a function, or a construction. -/
def NoOrigins (prog : Program) : Prop :=
  ∀ f sig, (structFree prog f = true ∨ constructs prog f = true) →
    Check.callSig prog f = .ok sig → sig.origin = none

/-- A construction of the fragment is no subscript read late. -/
theorem lateGetter_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    Check.lateGetter prog f = false := by
  simp only [constructs, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [Check.lateGetter, h.1]

/-- A call of the fragment is no subscript read late. -/
theorem lateGetter_field {prog : Program} {f : Name} (h : structFree prog f = true ∨ constructs prog f = true) :
    Check.lateGetter prog f = false := by
  rcases h with h | h
  · exact lateGetter_free h
  · exact lateGetter_constructs h

/-- An argument of the fragment that is a call calls a function or
constructs a struct. -/
theorem fieldArg_call {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : fieldArg prog P (.call f args) = true) :
    (structFree prog f = true ∨ constructs prog f = true) ∧ fieldArgs prog P args = true ∧
      (P.lookup f).isNone = true := by
  simp only [fieldArg] at h
  split at h
  · rename_i cons
    simp only [Bool.and_eq_true] at h
    exact ⟨.inr cons, h.2, h.1⟩
  · simp only [fieldExpr, Bool.and_eq_true] at h
    exact ⟨.inl h.1.2, h.2, h.1.1⟩

/-- No argument of the fragment is read late. -/
theorem fieldArg_not_late {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : fieldArg prog P e = true) :
    lateValue prog e = false ∧ isGetter prog e = false := by
  cases e with
  | call f args => simp [lateValue, isGetter, lateGetter_field (fieldArg_call h).1]
  | _ => exact ⟨rfl, rfl⟩

/-- An argument of the fragment that is a place is a variable or reads a
field of a struct parameter. -/
theorem fieldArg_place {prog : Program} {P : List (Name × Ty)} {p : Place}
    (h : fieldArg prog P (.place p) = true) : ∃ x steps, fieldSteps p = some (x, steps) := by
  cases p with
  | var x => exact ⟨x, [], rfl⟩
  | field q f =>
    cases hs : fieldSteps (.field q f) with
    | none => simp [fieldArg, fieldExpr, fieldRead, hs] at h
    | some pr => exact ⟨pr.1, pr.2, rfl⟩
  | index q i => simp [fieldArg, fieldExpr, fieldRead] at h
  | transferred q => simp [fieldArg, fieldExpr, fieldRead] at h

mutual
/-- Naming temporaries keeps an argument of the fragment. -/
theorem tempExpr_field {prog : Program} {P : List (Name × Ty)} (noOrigins : NoOrigins prog)
    (env : TyEnv) (acc : Temps) : (e : Expr) → fieldArg prog P e = true → tempExpr prog env acc e = (e, acc)
  | .call f args, h => by
    obtain ⟨callee, hargs, -⟩ := fieldArg_call h
    have ht := tempArgs_field noOrigins env acc args hargs
    cases hc : Check.callSig prog f with
    | error => simp [tempExpr, refCallee, hc, Except.toOption, ht]
    | ok sig =>
      have o := noOrigins f sig callee hc
      obtain ⟨self, params, result, origin, generic⟩ := sig
      simp only at o
      subst o
      simp [tempExpr, refCallee, hc, Except.toOption, ht]
  | .place p, h => by
    obtain ⟨x, steps, path⟩ := fieldArg_place h
    simp [tempExpr, tempPlace_fields prog env acc path]
  | .unary op a, h => by
    have ha : fieldArg prog P a = true := fieldArg_of_expr (by simpa [fieldArg, fieldExpr] using h)
    simp [tempExpr, tempExpr_field noOrigins env acc a ha]
  | .binary op a b, h => by
    simp only [fieldArg, fieldExpr, Bool.and_eq_true] at h
    simp [tempExpr, tempExpr_field noOrigins env acc a (fieldArg_of_expr h.1),
      tempExpr_field noOrigins env acc b (fieldArg_of_expr h.2)]
  | .int _, _ | .bool _, _ => rfl
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h => by simp [fieldArg, fieldExpr] at h

/-- Naming temporaries keeps the arguments of the fragment, passed to
parameters with no origin. -/
theorem tempArgs_field {prog : Program} {P : List (Name × Ty)} (noOrigins : NoOrigins prog)
    (env : TyEnv) (acc : Temps) : (args : List Expr) → fieldArgs prog P args = true →
    tempArgs prog env [] acc args = (args, acc)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp [tempArgs, tempExpr_field noOrigins env acc a h.1, wrapTemp,
      tempArgs_field noOrigins env acc rest h.2]
end

mutual
/-- With no owned slots to destroy, elaborating an argument of the
fragment keeps it. -/
theorem elabExpr_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = []) (top : Bool) :
    (e : Expr) → (after : List Place) → fieldArg ctx.prog P e = true → (elabExpr ctx top e after).out = e
  | .call f args, after, h => by
    obtain ⟨-, hargs, -⟩ := fieldArg_call h
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
      elabOps_field ctx owned args _ [] hargs]
  | .place p, after, h => by
    obtain ⟨x, steps, path⟩ := fieldArg_place h
    simp [elabExpr, elabPlace_fields ctx after false path]
  | .unary op a, after, h => by
    have ha : fieldArg ctx.prog P a = true := fieldArg_of_expr (by simpa [fieldArg, fieldExpr] using h)
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      out_no_drops, elabExpr_field ctx owned false a _ ha]
  | .binary op a b, after, h => by
    simp only [fieldArg, fieldExpr, Bool.and_eq_true] at h
    have ha := fieldArg_of_expr h.1
    have hb := fieldArg_of_expr h.2
    simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2,
      (fieldArg_not_late ha).1, (fieldArg_not_late hb).1,
      (fieldArg_not_late ha).2, Bool.false_eq_true, ite_false]
    split <;> simp [diff, Elaborated.op, withDropsOf, out_no_drops,
      elabExpr_field ctx owned false a _ ha, elabExpr_field ctx owned false b _ hb]
  | .int _, _, _ | .bool _, _, _ => rfl
  | .str _, _, h | .transfer _, _, h | .copy _, _, h | .method .., _, h | .list .., _, h
  | .listInit .., _, h | .withDrops .., _, h | .temp .., _, h => by simp [fieldArg, fieldExpr] at h

/-- With no owned slots to destroy, elaborating the arguments of the
fragment keeps them in order. -/
theorem elabOps_field (ctx : Ctx) {P : List (Name × Ty)} (owned : ctx.owned = []) :
    (es : List Expr) → (after held : List Place) → fieldArgs ctx.prog P es = true →
    (elabOps ctx es after held).out = es
  | [], _, _, _ => rfl
  | e :: rest, after, held, h => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp only [elabOps, (fieldArg_not_late h.1).1, (fieldArg_not_late h.1).2,
      Bool.false_eq_true, ite_false, elabExpr_field ctx owned false e _ h.1,
      elabOps_field ctx owned rest after held h.2]
end

end MojoGrimoire.Soundness
