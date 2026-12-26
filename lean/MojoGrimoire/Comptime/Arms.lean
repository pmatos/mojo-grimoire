import MojoGrimoire.Comptime.Meaning
import MojoGrimoire.Comptime.Decided

/-!
The branch of a `comptime if` that its condition chooses, and the others that a path of the
declaration may take.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value of the condition `c` of compile-time code. A number or a `Bool` is
one itself, and of any other value it is what `Bool` gives. -/
def truth (r : Reader) (sc : Scope) (c : Expr) : M Bool := do
  let sc := { sc with static := true }
  let c' ← r.expr sc c
  if let some b := (plainNorm c').truth? then return b
  match ← valueOf r sc .unknown c' with
  | .value e t => match (plainNorm e).truth? with
    | some b => pure b
    | none =>
      -- A struct of the program is asked by its `__bool__`, which needs no trait.
      let own := match t with
        | .struct s => !isLibraryName s && !isTupleName s
        | _ => false
      match ← valueOf r sc .bool (if own then .call condCall [e, .bool true, .bool false] else .call "Bool" [e]) with
      | .value b _ => match (plainNorm b).truth? with
        | some b => pure b
        | none => outside "a condition that is no number and no `Bool`"
      | _ => reject sc (.typeMismatch .bool .unknown)
  | _ => reject sc (.typeMismatch .bool .unknown)

/-- An arm of a `comptime if`: the number of its condition, the condition, and
its body. -/
abbrev Arm := Nat × Expr × List Stmt

/-- The arms of the `comptime if` with the condition `c`, whose number is `n`:
an `elif` is an arm too, and `else` is the last block. -/
def armsOf : Nat → Nat → Expr → List Stmt → List Stmt → List Arm × List Stmt
  | 0, n, c, a, b => ([(n, c, a)], b)
  | k + 1, n, c, a, b => match b with
    | [.ifElse (.call "$at" [.int m, .call "$ctif" [d]]) a' b'] =>
      let (arms, last) := armsOf k m.toNat d a' b'
      ((n, c, a) :: arms, last)
    | _ => ([(n, c, a)], b)

/-- The arm that runs, and the others that a path of the declaration may take:
none whose condition is known to be false, and none after one that is known to
be true. -/
def chooseArm (r : Reader) (sc : Scope) : List Arm × List Stmt → M (List Stmt × List (List Stmt))
  | ([], last) => pure (last, [])
  | ((n, c, body) :: arms, last) => do
    let known ← decided? (some n) none
    if ← truth r sc c then
      let rec rest : List Arm → M (List (List Stmt))
        | [] => pure [last]
        | (n, c, b) :: arms => do
          match ← decided? (some n) none with
          -- No path takes the block after cases that cover every value.
          | some true => pure (if c matches .call "$covers" _ then [] else [b])
          | some false => rest arms
          | none => (b :: ·) <$> rest arms
      let others ← if known.isSome then pure [] else rest arms
      pure (body, others)
    else
      let (chosen, others) ← chooseArm r sc (arms, last)
      pure (chosen, if known.isSome then others else body :: others)

end MojoGrimoire.Comptime
