import MojoGrimoire.Elab.Strip
import Init.Data.Nat.ToString

/-!
Allocating hidden origin cells assigns consecutive fresh numbers. Each issued type is a named reference-origin parameter of an actual resolved signature, including inside operands and indexed places.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
theorem expr_allocates (p : Program) (env : TyEnv) (acc : Temps) (e : Expr) : Allocates p acc (tempExpr p env acc e).2 := by
  match e with
  | .call name args =>
    simp only [tempExpr]
    refine (args_allocates p env _ acc args ?_).trans (wrapLateGetters_allocates p env _ _ args _ ?_)
    · intro t ht; apply paramTypes_permitted p env (.call name args) t
      unfold paramTypes; split at ht <;> simp_all
    · intro t ht; apply paramTypes_permitted p env (.call name args) t
      unfold paramTypes; split at ht <;> simp_all
  | .method obj name args =>
    simp only [tempExpr]
    refine (place_allocates p env acc obj).trans ((args_allocates p env _ _ args ?_).trans
      (wrapLateGetters_allocates p env _ _ args _ ?_))
    · intro t ht; apply paramTypes_permitted p env (.method obj name args) t
      unfold paramTypes; split at ht <;> simp_all
    · intro t ht; apply paramTypes_permitted p env (.method obj name args) t
      unfold paramTypes; split at ht <;> simp_all
  | .unary _ a | .temp _ a | .withDrops a _ _ _ => simpa only [tempExpr] using expr_allocates p env acc a
  | .binary op a b =>
    simp only [tempExpr]
    exact (expr_allocates p env acc a).trans (expr_allocates p env _ b)
  | .list _ es | .listInit _ es => simpa only [tempExpr] using args_allocates p env [] acc es (by simp)
  | .place loc | .transfer loc | .copy loc => simpa only [tempExpr] using place_allocates p env acc loc
  | .int _ | .bool _ | .str _ => exact .same
termination_by structural e

theorem place_allocates (p : Program) (env : TyEnv) (acc : Temps) (loc : Place) : Allocates p acc (tempPlace p env acc loc).2 := by
  match loc with
  | .var _ => exact .same
  | .field a _ | .transferred a => simpa only [tempPlace] using place_allocates p env acc a
  | .index a e => exact (place_allocates p env acc a).trans (expr_allocates p env _ e)
termination_by structural loc

theorem args_allocates (p : Program) (env : TyEnv) (tys : List (Option Ty)) (acc : Temps) (es : List Expr) (allows : ∀ t, some t ∈ tys → OriginType p t) :
  Allocates p acc (MojoGrimoire.Elab.tempArgs p env tys acc es).2 := by
  match es with
  | [] => exact .same
  | a :: rest =>
    simp only [MojoGrimoire.Elab.tempArgs]
    have head (t : Ty) (h : tys.head?.join = some t) : OriginType p t := by
      cases tys with
      | nil => simp at h
      | cons x xs => have e : x = some t := h; exact allows t (e ▸ List.mem_cons_self)
    have tail (t : Ty) (h : some t ∈ tys.tail) := allows t (List.mem_of_mem_tail h)
    split
    · exact (expr_allocates p env acc a).trans (args_allocates p env _ _ rest tail)
    · exact (expr_allocates p env acc a).trans ((preserves p env _ _ _ _ head).trans (args_allocates p env _ _ rest tail))
termination_by structural es
end

end MojoGrimoire.Check.TempPrefixPreservation
