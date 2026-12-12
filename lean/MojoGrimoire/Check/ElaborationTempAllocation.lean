import MojoGrimoire.Elab.Strip
import Init.Data.Nat.ToString

/-!
Allocating hidden origin cells assigns consecutive fresh numbers. Each issued type is a named reference-origin parameter of an actual resolved signature, including inside operands and indexed places.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

def OriginType (p : Program) (t : Ty) : Prop := ∃ env e, ∃ (sig : Signature), ∃ args os, refCallee p env e = some (sig,args) ∧ sig.origin = some os ∧ ∃ prm ∈ sig.params, prm.name ∈ os ∧ prm.ty = t

def paramTypes (p : Program) (env : TyEnv) (e : Expr) : List (Option Ty) :=
  match refCallee p env e with
  | some (⟨_,params,_,some os,_⟩,_) => tempParams os params
  | _ => []

theorem paramTypes_permitted (p : Program) (env : TyEnv) (e : Expr) (t : Ty) (mem : some t ∈ paramTypes p env e) : OriginType p t := by
  unfold paramTypes at mem
  cases h : refCallee p env e with
  | none => simp [h] at mem
  | some pair =>
    obtain ⟨sig, args⟩ := pair
    obtain ⟨self,params,r,o,b⟩ := sig
    cases o with
    | none => simp [h] at mem
    | some os =>
      simp only [h,tempParams,List.mem_map] at mem
      obtain ⟨prm,hm,hit⟩ := mem
      split at hit
      · rename_i name
        exact ⟨env,e,⟨self,params,r,some os,b⟩,args,os,h,rfl,prm,hm,by simp at name; exact name.1,Option.some.inj hit⟩
      · cases hit

inductive Allocates (prog : Program) (start : Temps) : Temps → Prop where
  | same : Allocates prog start start
  | issue {n cells} (before : Allocates prog start (n,cells)) (ty : Ty) (allowed : OriginType prog ty) : Allocates prog start (n+1,(n,ty)::cells)

theorem Allocates.trans {prog : Program} {a b c : Temps} (ab : Allocates prog a b) (bc : Allocates prog b c) : Allocates prog a c := by
  induction bc with
  | same => exact ab
  | issue _ ty allowed ih => exact ih.issue ty allowed

theorem preserves (p : Program) (env : TyEnv) (o : Option Ty) (a next : Expr) (acc : Temps) (permit : ∀ t, o = some t → OriginType p t) :
  Allocates p acc (wrapTemp p env o a next acc).2 := by
  cases o with
  | none => exact .same
  | some t =>
    cases flag : isTempArg p env a
    · simpa only [wrapTemp,flag,Bool.false_eq_true,ite_false] using Allocates.same (prog := p) (start := acc)
    · simpa only [wrapTemp,flag,ite_true] using Allocates.issue (prog := p) (start := acc) .same t (permit t rfl)

/-- Naming the hidden variables of the subscripts read late allocates only
origin types of the argument parameters. -/
theorem wrapLateGetters_allocates (p : Program) (env : TyEnv) (ps : List (Option Ty)) :
    ∀ (acc : Temps) (es es' : List Expr), (∀ t, some t ∈ ps → OriginType p t) →
      Allocates p acc (wrapLateGetters p env ps acc es es').2
  | acc, [], _, _ => by exact .same
  | acc, _ :: _, [], _ => by exact .same
  | acc, a :: as, e' :: es', allows => by
    simp only [wrapLateGetters]
    have head (t : Ty) (h : ps.head?.join = some t) : OriginType p t := by
      cases ps with
      | nil => simp at h
      | cons x xs => have e : x = some t := h; exact allows t (e ▸ List.mem_cons_self)
    split
    · exact (preserves p env _ _ _ _ head).trans
        (wrapLateGetters_allocates p env ps.tail _ as es'
          (fun t h => allows t (List.mem_of_mem_tail h)))
    · exact wrapLateGetters_allocates p env ps.tail acc as es'
        (fun t h => allows t (List.mem_of_mem_tail h))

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
  | .int _ | .bool _ | .str _ | .funRef _ => exact .same
  | .callValue _ c args =>
    simp only [tempExpr]
    exact (expr_allocates p env acc c).trans ((args_allocates p env [] _ args (by simp)).trans
      (wrapLateGetters_allocates p env [] _ args _ (by simp)))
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

theorem tempName_injective {a b : Nat} (h : tempName a = tempName b) : a = b := by
  have digits : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa [tempName, Nat.toString_eq_ofList_toDigits] using congrArg String.toList h
  have := congrArg (fun s => Nat.ofDigitChars 10 s 0) digits
  simpa only [Nat.ofDigitChars_ten_toDigits] using this


theorem Allocates.counters {p : Program} {a b : Temps} (h : Allocates p a b) : a.1 ≤ b.1 := by
  induction h with
  | same => exact Nat.le_refl _
  | issue _ _ _ ih => exact Nat.le_succ_of_le ih

theorem Allocates.bounded {p : Program} {start : Nat} {b : Temps} (h : Allocates p (start,[]) b) : ∀ d ∈ b.2, d.1 < b.1 := by
  induction h with
  | same => simp
  | issue h ty _ ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih d earlier)

end MojoGrimoire.Check.TempPrefixPreservation
