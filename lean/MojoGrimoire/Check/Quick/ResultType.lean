import MojoGrimoire.Check.PointerPlaces

/-!
The type of what a call gives, without its arguments when they do not
matter. Only a result that holds a pointer names what the call was passed
(`substOrigins`). For any other the signature says it all, while the origins
of the arguments take a walk of every call nested in them, each with a list
of all the places that its reference may point to (#305). The theorem lets
the compiled code use `quickExprTyAt` in place of `exprTyAt`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `exprTyAt`, which looks at the arguments of a call only when its result
holds a pointer. -/
def quickExprTyAt (prog : Program) (env : OriginEnv) : Expr → Option Ty
  | .withDrops e .. | .temp _ e => quickExprTyAt prog env e
  | .call f args => do
    let sig ← (callSig prog f).toOption
    if !holdsPointer sig.result then return sig.result
    return substOrigins sig.allParams (passedArgs prog env sig.params args) sig.result
  | .method p m args => do
    let l ← placeAt prog env p
    let sig ← (methodSig prog l.ty m args.length).toOption
    let self ← sig.self
    if !holdsPointer sig.result then return sig.result
    return substOrigins sig.allParams (⟨self.name, l.ty, (l.givenTo prog env sig.result).origin, passedKind self.conv (some l)⟩ ::
      passedArgs prog env sig.params args) sig.result
  | e => exprTyAt prog env e

/-- A type that holds no pointer names no origin to replace. -/
theorem substOrigins_plain {t : Ty} (h : (!holdsPointer t) = true) (params : List Param)
    (args : List PassedOrigin) : substOrigins params args t = t := by
  simp only [substOrigins, h, ↓reduceIte]

@[csimp] theorem exprTyAt_eq_quickExprTyAt : exprTyAt = quickExprTyAt := by
  funext prog env e
  fun_induction quickExprTyAt prog env e with
  | case1 e _ _ _ ih => simp only [exprTyAt, ih]
  | case2 _ e ih => simp only [exprTyAt, ih]
  | case3 f args =>
    simp only [exprTyAt]
    cases (callSig prog f).toOption with
    | none => rfl
    | some sig =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · next h => rw [substOrigins_plain h]
      · rfl
  | case4 p m args =>
    simp only [exprTyAt]
    cases placeAt prog env p with
    | none => rfl
    | some l =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases (methodSig prog l.ty m args.length).toOption with
      | none => rfl
      | some sig =>
        simp only [Option.bind_some]
        cases sig.self with
        | none => rfl
        | some self =>
          simp only [Option.bind_some]
          split
          · next h => rw [substOrigins_plain h]
          · rfl
  | case5 => rfl

end MojoGrimoire.Check
