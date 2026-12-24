import MojoGrimoire.Print.Comptime
import MojoGrimoire.Parse.Unpacking

/-!
The text of the statements that stand on one line, and of the patterns that
take a tuple apart in one (`MojoGrimoire.Print.Source`).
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
  | .refDecl x (.call "$typed" [.list t _, e]) => "ref " ++ x ++ ": " ++ tyText t ++ " = " ++ exprText 0 e
  | .refDecl x e => "ref " ++ x ++ " = " ++ exprText 0 e
  | .assign p e => placeText p ++ " = " ++ exprText 0 e
  | .expr (.call "$raise" []) => "raise"
  | .expr (.call "$ctassert" args) => "comptime assert " ++ argsText args
  | .expr (.call "assert" args) => "assert " ++ argsText args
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

/-- The word before a part that the statement `s` binds, in a pattern that
binds as `kind` says: none where it binds so too. -/
def partMark (kind : PatternKind) (s : Stmt) : String :=
  match kind, s with
  | .ref, .decl .. | .assign, .decl .. => "var "
  | .var, .refDecl .. | .assign, .refDecl .. | .var, .discard _ => "ref "
  | _, _ => ""

/-- The text of the pattern that takes apart the hidden variable `h`, among
the statements `ms` of the whole pattern (`unpackInto`), which binds as
`kind` says: the names or places of its parts, with a comma after a single
one, and each nested pattern in parentheses, which `fuel` bounds. -/
def patternText (kind : PatternKind) (ms : List Stmt) : Nat → Name → String
  | 0, _ => ""
  | fuel + 1, h =>
    let parts := (partsOf h ms).map fun
      | .decl x t e =>
        if isUnpacked x then "(" ++ patternText kind ms fuel x ++ ")" else partMark kind (.decl x t e) ++ x
      | .refDecl x e => partMark kind (.refDecl x e) ++ x
      | .assign p _ => placeText p
      | s => partMark kind s ++ "_"
    ", ".intercalate parts ++ (if parts.length == 1 then "," else "")

/-- The text `p` of a pattern, in parentheses when its first part has a word
of its own, which would be that of the whole pattern without them. -/
def wholePattern (p : String) : String :=
  if p.startsWith "var " || p.startsWith "ref " then "(" ++ p ++ ")" else p

/-- The word before the whole pattern of the statements `ms`, and how it
binds: as the first of an assignment, a `var` and a `ref` that a part has. -/
def patternWord (ms : List Stmt) : String × PatternKind :=
  let bound := ms.filter fun s => !(match s with | .decl x .. => isUnpacked x | _ => false)
  if bound.any (· matches .assign (.var _) _) then ("", .assign)
  else if bound.any (· matches .decl ..) then ("var ", .var)
  else if bound.any (· matches .refDecl ..) then ("ref ", .ref) else ("", .assign)

/-- The text of `var a, b: T = e`, `ref a, b = e` or `a, b = e`, whose
pattern is the statements `ms`. -/
def unpackText (ms : List Stmt) (h : Name) (t : Ty) (e : Expr) : String :=
  let (word, kind) := patternWord ms
  word ++ wholePattern (patternText kind ms unpackDepth h) ++ (if t == .unknown then "" else ": " ++ tyText t) ++
    " = " ++ exprText 0 e

/-- The lines at the depth `d` of the statement `s` of a pattern, before the
statements `rest`, if it is one: those of the whole pattern stand on the
line of the tuple that it takes apart, or in the head of a `for`. A place
with a type and its value are two statements too (`typedName`), and so is
the place that a `for` stores into (`targetName`). -/
def patternLines (d : Nat) (s : Stmt) (rest : List Stmt) : Option (List String) :=
  match s, rest with
  | .decl "$unpack" t (some e), rest => some (line d (unpackText (patternSplit rest).1 unpackName t e))
  | .decl "$typed" t (some e), .assign p _ :: _ =>
    some (line d (placeText p ++ ": " ++ tyText t ++ " = " ++ exprText 0 e))
  | .assign _ (.transfer (.var "$typed")), _ | .assign _ (.place (.var "$target")), _
  | .refDecl "$place" _, _ => some []
  | s, _ => (stmtPart? s).map fun _ => []

end MojoGrimoire.Print
