import MojoGrimoire.Print.Expr
import MojoGrimoire.Core.Pattern

/-!
The text of the patterns of a `match` (`MojoGrimoire.Core.Pattern`), and of
the heads of the statements that take one (#1810).
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

mutual
/-- The text of the pattern `p`, whose names are `names`, where the grammar
reads one with `as` (`ctx` 0), one with `|` (1), or one that no operator
divides (2). -/
def casePattern (names : List (BindingKind × Name)) (ctx : Nat) (p : Expr) : String :=
  match p with
  | .call "$any" [] => "_"
  | .call "$equals" [e] => "==" ++ exprText 11 e
  | .call "$member" [e] | .call "$value" [e] => exprText 0 e
  | .call "$tuple" ps => "(" ++ casePatterns names ps ++ (if ps.length == 1 then ",)" else ")")
  | .call "$elements" ps => "[" ++ casePatterns names ps ++ "]"
  | .call "$star" [p] => "*" ++ casePattern names 2 p
  | .call "$struct" (.list t [] :: ps) =>
    let args := casePatterns names ps
    if t == .unknown then "{" ++ args ++ "}" else tyText t ++ "(" ++ args ++ ")"
  | .call "$case" [.list t [], .str c] => (if t == .unknown then "" else tyText t) ++ "." ++ c
  | .call "$case()" (.list t [] :: .str c :: ps) =>
    (if t == .unknown then "" else tyText t) ++ "." ++ c ++ "(" ++ casePatterns names ps ++ ")"
  | .call "$or" [p, q] => parenIf (ctx > 1) (casePattern names 2 p ++ " | " ++ casePattern names 1 q)
  | .call "$as" [p, q] => parenIf (ctx > 0) (casePattern names 1 p ++ " as " ++ casePattern names 2 q)
  | .call f ps => match patternName? (.call f ps), patternField? f with
    | some (k, i), _ => k.keyword ++ ((names[i]?).map (·.2)).getD "_"
    | _, some x =>
      let text := casePatterns names ps
      x ++ "=" ++ (if text.startsWith "=" then " " else "") ++ text
    | _, _ => exprText 0 (.call f ps)
  | p => exprText 0 p

/-- The texts of the patterns `ps`, separated by commas. -/
def casePatterns (names : List (BindingKind × Name)) (ps : List Expr) : String :=
  match ps with
  | [] => ""
  | [p] => casePattern names 0 p
  | p :: ps => casePattern names 0 p ++ ", " ++ casePatterns names ps
end

/-- The text of the condition `c` of an `if` or a `while` that guards the
block `b`, which starts with the names of its pattern, if it has one. -/
def conditionText (c : Expr) (b : List Stmt) : String :=
  match c with
  | .call "$ifcase" [p, e] | .call "$guardcase" [p, e] =>
    "case " ++ casePattern (binders b).1 0 p ++ " = " ++ exprText 0 e
  | c => exprText 0 c

/-- The text of the head of a case with the pattern `p`, whose block is `b`. -/
def caseText (p : Expr) (b : List Stmt) : String :=
  let (names, rest) := binders b
  "case " ++ casePattern names 0 p ++ ((caseCondition rest).1.map (" if " ++ exprText 0 ·)).getD "" ++ ":"

/-- Whether the statement `s` stands on the line of a pattern: it declares
one of its names, or is the condition of its case. -/
def onPatternLine (s : Stmt) : Bool := (binderOf? s).isSome || s matches .expr (.call "$when" _)

end MojoGrimoire.Print
