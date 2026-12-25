import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Moves

/-!
The names of what makes a value from another of its type by keyword,
`T(copy=x)` and `T(move=x^)` (#1594, #1891).

Both stand for a function of the library that takes the value and gives it back,
which moves it once: `def F(var value: T) -> T: return value^`.

So the value `x` in `T(copy=x)` moves at its last use as any other argument
does, and is copied before. `T(move=x)` is that call wherever it stands. `T(copy=x)`
makes no value of its own in three places: where it copies `x`, the copy is the
value; where it is an argument, the parameter takes `x`; and where nothing reads
it, nothing is made (`Expr.uncopied`).
-/

namespace MojoGrimoire.Core

/-- The function that `T(copy=x)` stands for, where `t` is the text of `T`. -/
def copyMaker (t : String) : Name := functionName "copied" [t]

/-- The function that `T(move=x)` stands for, where `t` is the text of `T`. -/
def moveMaker (t : String) : Name := functionName "moved" [t]

/-- Whether `f` is a function that gives the value that it takes with no move: the
one that a `T(copy=x)` stands for in a place where nothing sees it (`Expr.given`). -/
def isGiver (f : Name) : Bool := f.startsWith "$given["

/-- Whether `f` is a function that `copyMaker` names, or one that `isGiver` holds of. -/
def isCopyMaker (f : Name) : Bool := f.startsWith "$copied[" || isGiver f

/-- The expression `e` of an arm of a conditional or the argument of `len`: a
`T(copy=x)` there gives `x` with no move. -/
def Expr.given : Expr → Expr
  | .call f [x] => if f.startsWith "$copied[" then .call ("$given" ++ (f.drop 7).toString) [x] else .call f [x]
  | e => e

/-- What the call `e` that stands for `T(copy=x)` copies, `x`, if it is one, with
or without the places that die around it. -/
def Expr.copied? : Expr → Option Expr
  | .withDrops e _ _ _ => e.copied?
  | .call f [x] => if isCopyMaker f then some x else none
  | _ => none

/-- The expression `e`, with `x` for a `T(copy=x)`. -/
def Expr.copySource : Expr → Expr
  | .withDrops e pre early post => .withDrops e.copySource pre early post
  | .call f [x] => if isCopyMaker f then x else .call f [x]
  | e => e

/-- The expression `e` where nothing sees the function that a `T(copy=x)` stands
for: `x` itself, taken in its turn, unless it is a place that is copied, which the
call gives as it is. -/
def Expr.uncopied : Expr → Expr
  | .withDrops (.call f [x]) pre early post =>
    if !isCopyMaker f || x matches .place _ || x.dyingAfter?.isSome then .withDrops (.call f [x]) pre early post
    else .withDrops x.uncopied [] [] (pre ++ early ++ post)
  | .call f [x] =>
    if !isCopyMaker f || x matches .place _ || x.dyingAfter?.isSome then .call f [x] else
      match x.asTransfer with
      | .transfer p => .withDrops (.transfer p) [] [] []
      | _ => x.uncopied
  | e => e

/-- The type and the keyword of the call that `f` stands for, as a program writes
them, if it is one of `copyMaker` and `moveMaker`. -/
def makerText? (f : Name) : Option String :=
  [("$copied[", "copy="), ("$given[", "copy="), ("$moved[", "move=")].findSome? fun (mark, x) =>
    if f.startsWith mark then some (((f.drop mark.length).dropEnd 1).toString ++ "(" ++ x) else none

end MojoGrimoire.Core
