import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.Reach

/-!
The variables that hold a value at a point of a body (#1822).

A pointer to any origin may point to each variable in scope. A use of it is a
use of those that hold a value on every path that leads there. One that some
path moved, or left without a value, dies as if there were no such pointer
(`MojoGrimoire.Elab.Slots.reach`). This walk of the statements before the
point finds which those are.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The variables without a value on some path to a point of a body; none when no path leads there. -/
abbrev Unvalued := Option (List Name)

/-- The variables without a value where the paths of `a` and `b` meet. -/
def Unvalued.join : Unvalued → Unvalued → Unvalued
  | none, b => b
  | a, none => a
  | some a, some b => some (a ++ b.filter fun x => !a.contains x)

/-- Whether the method `m` with `n` arguments takes its receiver `x^`, a variable of `env`, as its own. -/
def ownsReceiver (prog : Program) (env : List (Name × Ty)) (x m : Name) (n : Nat) : Bool :=
  (((env.lookup x).bind fun t => (methodSig prog t m n).toOption).bind (·.self)).any
    fun self => self.conv == .owned || self.conv == .deinit

mutual
/-- The variables whose whole value the expression `e` moves away. A borrowed `x^` stays in `x`. -/
def movedVars (prog : Program) (env : List (Name × Ty)) : Expr → List Name
  | .transfer (.var x) => [x]
  | .place p | .copy p | .transfer p => movedVarsAt prog env p
  | .call _ es | .list _ es | .listInit _ es => movedVarsIn prog env es
  | .method p m es =>
    let receiver := match p with
      | .transferred (.var x) => if ownsReceiver prog env x m es.length then [x] else []
      | _ => []
    receiver ++ movedVarsAt prog env p ++ movedVarsIn prog env es
  | .callValue _ c es => movedVars prog env c ++ movedVarsIn prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => movedVars prog env a
  | .binary _ a b => movedVars prog env a ++ movedVars prog env b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The variables whose whole value reaching the place `p` moves away. -/
def movedVarsAt (prog : Program) (env : List (Name × Ty)) : Place → List Name
  | .var _ => []
  | .field p _ | .transferred p => movedVarsAt prog env p
  | .index p i => movedVarsAt prog env p ++ movedVars prog env i
  | .deref _ e => movedVars prog env e

/-- The variables whose whole value one of `es` moves away. -/
def movedVarsIn (prog : Program) (env : List (Name × Ty)) : List Expr → List Name
  | [] => []
  | e :: es => movedVars prog env e ++ movedVarsIn prog env es
end

mutual
/-- The variables without a value after the statement `s`, given those before it, `gone`, and those
where a `break` in it leaves the loop around it. -/
def unvaluedAfter (prog : Program) (env : List (Name × Ty)) (gone : List Name) : Stmt → Unvalued × Unvalued
  | .decl x _ none => (some (x :: gone), none)
  | .decl x _ (some e) => (some ((movedVars prog env e ++ gone).filter (· != x)), none)
  | .assign (.var x) e => (some ((movedVars prog env e ++ gone).filter (· != x)), none)
  | .assign p e => (some (movedVarsAt prog env p ++ movedVars prog env e ++ gone), none)
  | .expr (.call "$raise" _) | .ret _ | .loopExit .continueLoop | .loopExit .nextCase => (none, none)
  | .loopExit .breakLoop => (none, some gone)
  | .refDecl _ e | .discard e | .expr e => (some (movedVars prog env e ++ gone), none)
  | .print es => (some (movedVarsIn prog env es ++ gone), none)
  | .ifElse c a b =>
    let head := movedVars prog env c ++ gone
    let (yesAfter, yesBroke) := if canTake c true then unvaluedBlock prog env (some head) a else (none, none)
    let next := if [.call "$finally" [], .call "$success" [], .call "$leaving" []].contains c then yesAfter else some head
    let (noAfter, noBroke) := if canTake c false then unvaluedBlock prog env next b else (none, none)
    (if next == some head then Unvalued.join yesAfter noAfter else noAfter, Unvalued.join yesBroke noBroke)
  | .whileLoop c body =>
    let head := movedVars prog env c ++ gone
    let (_, b) := unvaluedBlock prog env (some head) body
    (Unvalued.join (if canTake c false then some head else none) b, none)
  | _ => (some gone, none)

/-- The variables without a value after a block, given those before it (`unvaluedAfter`). -/
def unvaluedBlock (prog : Program) (env : List (Name × Ty)) (gone : Unvalued) : List Stmt → Unvalued × Unvalued
  | [] => (gone, none)
  | s :: rest => match gone with
    | none => (none, none)
    | some gone =>
      let (here, broke) := unvaluedAfter prog env gone s
      let (last, b) := unvaluedBlock prog env here rest
      (last, Unvalued.join broke b)
end

end MojoGrimoire.Elab
