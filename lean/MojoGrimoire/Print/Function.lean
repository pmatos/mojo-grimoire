import MojoGrimoire.Parse.Unpacking
import MojoGrimoire.Parse.WithForm
import MojoGrimoire.Print.Comptime

/-!
Printing statements and functions, with their decorators
(`MojoGrimoire.Print.Source`).
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The text of an argument of a decorator. -/
def decoratorArgText : DecoratorArg → String
  | .text s => stringText s
  | .number n => toString n
  | .level x => "." ++ x
  | .keyText k s => k ++ "=" ++ stringText s
  | .keyBool k b => k ++ "=" ++ (if b then "True" else "False")
  | .keyName k x => k ++ "=" ++ x

/-- The text of a decorator. -/
def decoratorText (d : Decorator) : String :=
  "@" ++ d.name ++ (d.args.map fun as => "(" ++ ", ".intercalate (as.map decoratorArgText) ++ ")").getD ""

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

/-- The text of the head of the `def` in a block, up to its `:`. -/
def nestedText (h : NestedHead) : String :=
  let (slash, star) := match h.toExprs with
    | [_, _, _, _, slash, star, _, _, _, _, _, _] => (slash, star)
    | _ => (.int (-1), .int (-1))
  let result := if h.result == .noneType && h.origin.isNone then "" else
    headResultText ((h.origin.getD []).map .str) h.origin.isSome (tyText h.result)
  "def " ++ h.name ++ bracketsText { params := h.brackets } ++ "(" ++
    markedText slash star (h.params.map fun p => exprText 0 (paramExpr h.defaults p)) ++ ")" ++
    (if h.raises then " raises" else "") ++
    capturesText h.captures.isSome ((h.captures.getD []).map fun c => (.call c.mode [], exprText 0 (.call c.mode c.target.toList))) ++
    result ++ claimsText { claims := h.claims }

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

mutual
/-- The lines of a statement at the depth `d`. An `else` block that holds
one `if` alone is written `elif`, as the parser reads it. -/
def stmtLines (d : Nat) : Stmt → List String
  | .ifElse (.call "$finally" []) [s@(.ifElse (.call "$try" []) _ _)] b =>
    stmtLines d s ++ line d "finally:" ++ blockLines (d + 1) b
  | .ifElse (.call "$finally" []) a b =>
    line d "try:" ++ blockLines (d + 1) a ++ line d "finally:" ++ blockLines (d + 1) b
  | .ifElse (.call "$try" []) a b =>
    let handler := match b with
      | .decl x _ (some (.call "$caught" [])) :: rest =>
        line d ("except " ++ x ++ ":") ++ blockLines (d + 1) rest
      | b => line d "except:" ++ blockLines (d + 1) b
    match a with
    | [.ifElse (.call "$success" []) body success] =>
      line d "try:" ++ blockLines (d + 1) body ++ handler ++
        line d "else:" ++ blockLines (d + 1) success
    | a => line d "try:" ++ blockLines (d + 1) a ++ handler
  | .ifElse (.call "$else" []) a b => stmtsLines d a ++ line d "else:" ++ blockLines (d + 1) b
  | .ifElse (.call "$with" []) held _ => line d ("with " ++ withText held ++ ":") ++ withLines d held
  | .ifElse (.call "$ctif" [c]) a b =>
    line d ("comptime if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines true d b
  | .ifElse c@(.call "$def" es) a _ => match NestedHead.ofExprs? es with
    | some h => line d (nestedText h ++ ":") ++ blockLines (d + 1) a
    | none => line d ("if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a
  | .ifElse c a b => line d ("if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines false d b
  | .whileLoop (.call "$ctfor" [source]) (.decl x _ none :: body) =>
    line d ("comptime for " ++ x ++ " in " ++ exprText 0 source ++ ":") ++ blockLines (d + 1) body
  | .whileLoop (.call "$for" [source]) (.decl "$target" _ none :: .assign p _ :: body) =>
    line d ("for " ++ placeText p ++ " in " ++ exprText 0 source ++ ":") ++
      (if body.isEmpty then line (d + 1) "\"\"" else blockLines (d + 1) body)
  | .whileLoop c@(.call f [source]) (s@(.decl x _ none) :: body) =>
    match loopBinding? f with
    | some b =>
      -- A suite of skipped string literals has no statements, unlike `pass`.
      let (ms, own) := if isUnpacked x then patternSplit body else ([], body)
      let x := if isUnpacked x then patternText ms unpackDepth x else x
      line d ("for " ++ b.keyword ++ x ++ " in " ++ exprText 0 source ++ ":") ++
        (if own.isEmpty then line (d + 1) "\"\"" else blockLines (d + 1) body)
    | none => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) (s :: body)
  | .whileLoop c body => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) body
  | s => line d (simpleText s)
termination_by s => (sizeOf s, 0)

/-- The lines of the body of a `with` at the depth `d`, whose statements
before the body are among those given (`withText`). -/
def withLines (d : Nat) : List Stmt → List String
  | [] => []
  | s :: rest => (match s with
    | .ifElse (.call "$body" _) body _ => blockLines (d + 1) body
    | .ifElse _ inner _ => withLines d inner
    | _ => []) ++ withLines d rest
termination_by ss => (sizeOf ss, 0)

/-- The lines of the `else` block `b` of an `if` at the depth `d`: none
when it is empty, and an `elif` when it holds one `if` alone, a `comptime
if` as the `if` before it when `ct` holds. -/
def elseLines (ct : Bool) (d : Nat) : List Stmt → List String
  | [] => []
  | [s@(.ifElse (.call "$try" []) _ _)] | [s@(.ifElse (.call "$finally" []) _ _)]
  | [s@(.ifElse (.call "$else" []) _ _)]
  | [s@(.ifElse (.call "$def" _) _ _)] =>
    line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse (.call "$ctif" [c]) a b)] =>
    if ct then line d ("elif " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
    else line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse c a b)] =>
    if ct then line d "else:" ++ stmtLines (d + 1) s
    else line d ("elif " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
  | b => line d "else:" ++ blockLines (d + 1) b
termination_by b => (sizeOf b, 2)

/-- The lines of a block at the depth `d`. An empty block, which no program
writes, is `pass`. -/
def blockLines (d : Nat) : List Stmt → List String
  | [] => line d "pass"
  | s :: rest => stmtsLines d (s :: rest)
termination_by b => (sizeOf b, 1)

/-- The lines of the statements `ss` at the depth `d`. -/
def stmtsLines (d : Nat) : List Stmt → List String
  | [] => []
  | s :: rest => (patternLines d s rest).getD (stmtLines d s) ++ stmtsLines d rest
termination_by ss => (sizeOf ss, 0)
end

/-- The text of the place `o` of an origin: an origin parameter by its name. -/
def refPartText (o : OriginPart) : String :=
  match originName? o.root with
  | some x => if o.bare.steps.isEmpty then x else x ++ ".origin"
  | none => originPartText o

/-- The text of a parameter. A `read` parameter named `imm`, `mut`, `out`,
`deinit` or `read` is written with `imm` to distinguish its name
from a convention (including the removed `read`). A missing annotation on a later method parameter
stays absent so that it remains an invalid type. One whose reference has an
origin of its own, in `refs`, is written `ref [o] x: T`. -/
def paramText (refs : List (Name × List OriginPart)) (p : Param) : String :=
  ((refs.lookup p.name).elim (paramConvText p.conv p.name) fun os =>
    "ref [" ++ ", ".intercalate (os.map refPartText) ++ "] ") ++ p.name ++ (if p.ty == .unknown then "" else ": " ++ tyText p.ty)

/-- The text of the result of a function: `-> ref [o₁, …] T` for one that
returns a reference, `-> Span[T, origin_of(o₁, …)]` for one that returns a
view, or `-> StringSpan[origin_of(o₁, …)]` for a view of a text, nothing for
one that returns `None`, and `-> T` otherwise. The parameters of an origin
that have a part of the rest for their own, in `refs`, are not written. -/
def resultText (refs : List (Name × List OriginPart)) (fd : FunDecl) : String :=
  let view (o : Name) := fd.params.any fun p => p.name == o && p.ty matches .listIter _ (.view _)
  let given (o : OriginPart) := if o.steps.isEmpty && view o.root then o.root ++ ".origin" else
    match originName? o.root with
    | some x => if fd.params.any (·.name == x) then x ++ ".origin" else x
    | none => originPartText o
  let shared (os : List OriginPart) (o : OriginPart) := (refs.lookup o.root).any
    (·.all fun p => os.any fun q => q.root != o.root && p.bare.within q.bare)
  let origin := fd.origin.map fun os => os.filter (!shared os ·)
  match origin, fd.result with
  | some os, .listIter (.struct "$text") _ =>
    let places := os.map fun o => if view o.root then given o else o.root ++ "[0]"
    " -> StringSpan[origin_of(" ++ ", ".intercalate places ++ ")]"
  | some os, .listIter t (.view _) =>
    " -> Span[" ++ tyText t ++ ", origin_of(" ++ ", ".intercalate (os.map (·.root ++ "[0]")) ++ ")]"
  | some os, _ => " -> ref [" ++ ", ".intercalate (os.map given) ++ "] " ++ tyText fd.result
  | none, _ => if fd.result == .noneType then "" else " -> " ++ tyText fd.result

/-- The lines of a function at the depth `d`, with its parameters in brackets
and its claims, `sig`, and the default values and the markers of its
parameters, which `extras` holds. A copy or a move initializer is an
`__init__` whose parameter after `out self` is keyword-only, after `*`
(`copyInitName`). -/
def funLines (d : Nat) (fd : FunDecl) (sig : CtSig := {})
    (extras : List (Name × Expr) × Markers := ([], {})) : List String :=
  let (ds, m) := extras
  let special := fd.name == copyInitName || fd.name == moveInitName
  let name := if special then "__init__" else fd.name
  let star := if special then some 1 else m.star
  let ps := fd.params.zipIdx.flatMap fun (p, i) =>
    (if star == some i then ["*"] else []) ++
      [paramText m.refs p ++ ((ds.lookup p.name).elim "" (" = " ++ exprText 0 ·))] ++
      (if m.slash == some (i + 1) then ["/"] else [])
  line d ("def " ++ name ++ bracketsText sig ++ "(" ++ ", ".intercalate ps ++ ")" ++
    effectText fd.effect ++ resultText m.refs fd ++ claimsText sig ++ ":") ++ blockLines (d + 1) fd.body

/-- The lines at the depth `d` of the decorators that `prog` keeps for the
declaration under `key`, the `i`th of its name. -/
def decoratorLines (prog : Program) (d : Nat) (key : Name) (i : Nat := 0) : List String :=
  ((prog.decorators.lookup (overloadName key i)).getD []).flatMap fun a => line d (decoratorText a)

end MojoGrimoire.Print
