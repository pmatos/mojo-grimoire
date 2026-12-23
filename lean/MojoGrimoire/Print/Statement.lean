import MojoGrimoire.Print.Comptime
import MojoGrimoire.Parse.WithForm

/-!
The printer of the statements that hold no block, of the patterns that take
a tuple apart, and of the head of a `with` (#499, #1332, #1821). The
statements that hold blocks are in `MojoGrimoire.Print.Source`.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The text of an augmented assignment that the parser reads as a call of
the callee `+=`, `-=` or `*=` (`augCallee`), if `f` is one. -/
def augText (f : Name) : Option String :=
  if augOps.any (·.1 == f) then some f else none

/-- The indentation of a line at the depth `d`, four spaces a level. -/
def indent (d : Nat) : String := "".pushn ' ' (4 * d)

/-- A line at the depth `d`. -/
def line (d : Nat) (s : String) : List String := [indent d ++ s]

/-- The text of a simple statement, one that holds no block. -/
def simpleText : Stmt → String
  | .pass => "pass"
  | .decl x t init =>
    if let some c := constName? x then constText c {} t init else
    let annot := if t == .unknown then "" else ": " ++ tyText t
    "var " ++ x ++ annot ++ (init.map (" = " ++ exprText 0 ·)).getD ""
  | .refDecl x e => "ref " ++ x ++ " = " ++ exprText 0 e
  | .assign p e => placeText p ++ " = " ++ exprText 0 e
  | .expr (.call "$raise" []) => "raise"
  | .expr (.call "$ctassert" args) => "comptime assert " ++ argsText args
  | .expr (.call "$raise" [e]) => "raise " ++ exprText 0 e
  | .expr (.call f [.place p, e]) => match augText f with
    | some op => placeText p ++ " " ++ op ++ " " ++ exprText 0 e
    | none => exprStmtText (.call f [.place p, e])
  | .expr e => exprStmtText e
  | .discard e => "_ = " ++ exprText 0 e
  | .print args => "print(" ++ argsText args ++ ")"
  | .ret none => "return"
  | .ret (some e) => "return " ++ exprText 0 e
  | .loopExit k => k.keyword
  | .drop p => "pass  # drop " ++ placeText p
  | .dropIfPresent p => "pass  # drop if present " ++ placeText p
  | .ifElse .. | .whileLoop .. => "pass"

/-- The text of the pattern that takes apart the hidden variable `h`, among
the statements `ms` of the whole pattern (`unpackInto`): the names or places
of its parts, with a comma after a single one, and each nested pattern in
parentheses, which `fuel` bounds. -/
def patternText (ms : List Stmt) : Nat → Name → String
  | 0, _ => ""
  | fuel + 1, h =>
    let parts := (partsOf h ms).map fun
      | .decl x _ _ => if isUnpacked x then "(" ++ patternText ms fuel x ++ ")" else x
      | .refDecl x _ => x
      | .assign p _ => placeText p
      | _ => "_"
    ", ".intercalate parts ++ (if parts.length == 1 then "," else "")

/-- The text of `var a, b: T = e`, `ref a, b = e` or `a, b = e`, whose
pattern is the statements `ms`. -/
def unpackText (ms : List Stmt) (h : Name) (t : Ty) (e : Expr) : String :=
  let bound := ms.filter fun s => !(match s with | .decl x .. => isUnpacked x | _ => false)
  (if bound.any (· matches .decl ..) then "var " else if bound.any (· matches .refDecl ..) then "ref " else "") ++
    patternText ms unpackDepth h ++ (if t == .unknown then "" else ": " ++ tyText t) ++ " = " ++ exprText 0 e

/-- The lines at the depth `d` of the statement `s` of a pattern, before the
statements `rest`, if it is one: those of the whole pattern stand on the
line of the tuple that it takes apart, or in the head of a `for`. -/
def patternLines (d : Nat) (s : Stmt) (rest : List Stmt) : Option (List String) :=
  match s with
  | .decl "$unpack" t (some e) => some (line d (unpackText (patternSplit rest).1 unpackName t e))
  | s => (stmtPart? s).map fun _ => []

/-- The text of the target of a `with` that the statements `taken` bind
(`bindEntered`), after its manager: nothing when the program names none. -/
def targetText : List Stmt → String
  | .decl "$unpack" _ _ :: ms =>
    " as " ++ (if ms.any (· matches .decl ..) then "var " else if ms.any (· matches .refDecl ..) then "ref " else "") ++
      "(" ++ patternText (patternSplit ms).1 unpackDepth unpackName ++ ")"
  | .decl "$stored" _ _ :: .assign p _ :: _ => " as " ++ placeText p
  | .decl x _ _ :: _ => if x == enteredName then "" else " as " ++ x
  | .refDecl x _ :: _ => " as ref " ++ x
  | _ => ""

/-- The text of the head of a `with`, after its keyword: the manager and its
target, from the statements `held` that it holds (`withForm`). -/
def withText : List Stmt → String
  | [.ifElse (.call "$within" [.place m]) taken _] => placeText m ++ targetText taken
  | [.decl _ _ (some e), .ifElse _ taken _] => exprText 0 e ++ targetText taken
  | _ => ""

end MojoGrimoire.Print
