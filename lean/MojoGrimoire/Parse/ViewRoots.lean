import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.Patterns
import MojoGrimoire.Parse.String

/-!
What the views that a comprehension gathers are taken from (#1820).

The list that `[w.strip() for w in s.split(",")]` makes shows what `s` holds.
The place `s` is found by going back from the element: from a text to what it
is a part of, and from the name of a loop to what the loop walks.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the method `m` of a text gives views of it, or a list or an iterator
of them. -/
def partMethod (m : Name) : Bool :=
  (ViewOp.ofMethod m).isSome || (PieceOp.ofMethod m).isSome || loopedPieces.any (·.1 == m) || (sliceOf m).isSome ||
    ["strip", "lstrip", "rstrip", "split", "splitlines", "removeprefix", "removesuffix"].contains m

/-- The names that a loop of a comprehension over `source` with the pattern
`target` binds to texts or lists of them, each with what gives it. -/
def loopSources (target source : Expr) : List (Name × Expr) :=
  match target, source with
  | .place (.var x), _ => [(x, source)]
  | .call _ [_, .place (.var x)], .call "enumerate" (a :: _) => [(x, a)]
  | _, _ => []

mutual
/-- The place that the text at the place `p` is a part of, `fuel` steps back at
most, where a loop over each of `loops` binds the name before it. A subscript
names a part of what it is taken from. -/
def placeRoot (loops : List (Name × Expr)) : Nat → Place → Option Place
  | 0, _ => none
  | fuel + 1, p => match p with
    | .var x => match loops.lookup x with
      | some e => viewRoot loops fuel e
      | none => some (.var x)
    | .field q x => do
      let r ← placeRoot loops fuel q
      if r == q then some (.field q x) else none
    | .index q _ => placeRoot loops fuel q
    | .transferred q => placeRoot loops fuel q
    | .deref _ e => viewRoot loops fuel e

/-- The place that the views which the expression `e` gives are taken from, as
`placeRoot` says. -/
def viewRoot (loops : List (Name × Expr)) : Nat → Expr → Option Place
  | 0, _ => none
  | fuel + 1, e => match e with
    | .place p | .transfer p | .copy p => placeRoot loops fuel p
    | .method p m _ => if partMethod m then placeRoot loops fuel p else none
    | .call f [a] => if f == "List" || f == "reversed" || f == "StringSpan" then viewRoot loops fuel a
      else if f == "enumerate" then viewRoot loops fuel a else if f == compCall then clausesRoot loops fuel a else none
    | _ => none

/-- The place that the elements of the comprehension with the clauses `e` are
taken from, as `placeRoot` says. -/
def clausesRoot (loops : List (Name × Expr)) : Nat → Expr → Option Place
  | 0, _ => none
  | fuel + 1, e => match e with
    | .call "$each" [a] => viewRoot loops fuel a
    | .call "$when" [_, e] => clausesRoot loops fuel e
    | .call _ [target, source, e] => clausesRoot (loopSources target source ++ loops) fuel e
    | _ => none
end

/-- The empty list that the comprehension with the clauses `e` starts from when
it gathers views, which shows what the place that they are taken from does. -/
def TyEnv.noViews (prog : Program) (env : TyEnv) (e : Expr) : Option Expr := do
  let p ← clausesRoot [] 64 e
  let t ← env.placeTy prog p
  let source ← ViewSource.ofTy? t
  let f := stringCallee (GatherOp.empty source).method
  return .call (if isTextSpan t then viewedCallee f [0] else f) [.place p]

end MojoGrimoire.Parse
