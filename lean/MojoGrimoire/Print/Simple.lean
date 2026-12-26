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
    if let some c := constName? x then
      match init.bind localFamily? with
      | some (h, e) => constText c { params := h.brackets, claims := h.claims } h.result (some e)
      | none => constText c {} t init
    else
    let annot := if t == .unknown then "" else ": " ++ tyText t
    "var " ++ x ++ annot ++ (init.map (" = " ++ exprText 0 ·)).getD ""
  | .refDecl x (.call "$typed" [.list t _, e]) => "ref " ++ x ++ ": " ++ tyText t ++ " = " ++ exprText 0 e
  | .refDecl x e => "ref " ++ x ++ " = " ++ exprText 0 e
  | .assign p e =>
    -- A name after `*` is one only after `var`.
    let text := placeText p
    (if text.startsWith "*" then "var " else "") ++ text ++ " = " ++ exprText 0 e
  | .expr (.call "$raise" []) => "raise"
  | .expr (.call "$ctassert" args) => "comptime assert " ++ argsText args
  | .expr (.call "assert" args) => "assert " ++ argsText args
  | .expr (.call "$raise" [e]) => "raise " ++ exprText 0 e
  | .expr (.call f [.place p, e]) => match augText f with
    | some op => placeText p ++ " " ++ op ++ " " ++ exprText 0 e
    | none => exprStmtText (.call f [.place p, e])
  | .expr e => exprStmtText e
  | .discard (.call "$operator" [e]) => "var *" ++ exprText 14 e ++ ", = (0,)"
  | .discard e => "_ = " ++ exprText 0 e
  | .print args => "print(" ++ argsText args ++ ")"
  | .ret none => "return"
  | .ret (some e) => "return " ++ exprText 0 e
  | .loopExit k => k.keyword
  | .drop p => "pass  # drop " ++ placeText p
  | .dropIfPresent p => "pass  # drop if present " ++ placeText p
  | .ifElse .. | .whileLoop .. => "pass"

/-- Whether the statement `s` of a pattern takes what `*` stands for
(`restItems`). -/
def takesRest : Stmt → Bool
  | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .discard e => (e matches .place (.index _ (.call "$rest" _)))
  | _ => false

/-- The word before a part that the statement `s` binds, in a pattern that
binds as `kind` says: none where it binds so too, and none for the view that a
`for` gives to the name after `*`. -/
def partMark (kind : PatternKind) (s : Stmt) : String :=
  match kind, s with
  | .ref, .decl .. => if takesRest s then "" else "var "
  | .assign, .decl .. => "var "
  | .var, .refDecl .. | .assign, .refDecl .. | .var, .discard _ => "ref "
  | .assign, .assign (.deref _ (.call "$late" _)) _ => "var "
  | _, _ => ""

/-- The texts `parts` of a pattern in brackets for the hidden variable `h` with
the part `*_`, for which no statement stands, where the statements `ms` of the
pattern say that there is one. -/
def withSkipped (h : Name) (ms : List Stmt) (parts : List String) : List String :=
  let opened := ms.any fun
    | .expr (.call "$length" (.place (.var x) :: _ :: .bool more :: _)) => x == h && more
    | _ => false
  let own := ms.filter (patternOwner? · == some h)
  if !opened || own.any takesRest then parts else
  let star := own.findSome? fun
    | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .discard e => match e with
      | .place (.index _ (.call "$item" [_, _, .int (.ofNat k)])) => some k
      | _ => none
    | _ => none
  parts.take (star.getD 0) ++ ["*_"] ++ parts.drop (star.getD 0)

/-- The text of the pattern that takes apart the hidden variable `h`, among
the statements `ms` of the whole pattern (`unpackInto`, `elementsInto`), which
binds as `kind` says: the names or places of its parts, those of a tuple with a
comma after a single one and in parentheses when `inner` holds, those of a
sequence in brackets. `fuel` bounds how deep patterns nest. -/
def patternText (kind : PatternKind) (ms : List Stmt) (inner : Bool := false) : Nat → Name → String
  | 0, _ => ""
  | fuel + 1, h =>
    let parts := (ms.filter fun s => patternOwner? s == some h && !(s matches .expr _)).map fun s =>
      (if takesRest s then "*" else "") ++ match s with
        | .decl x _ _ =>
          if isUnpacked x || isHeldSequence x then patternText kind ms true fuel x else partMark kind s ++ x
        | .refDecl x _ => partMark kind s ++ x
        | .assign (.deref _ (.call "$late" [e])) _ => partMark kind s ++ exprText 0 e
        | .assign (.deref x e) _ =>
          if isHeldSequence h && x != "$refNone" then
            (if e matches .call "$operator" _ then "ref " else "") ++ exprText 0 e
          else placeText (.deref x e)
        | .assign p _ => placeText p
        | s => partMark kind s ++ "_"
    if isHeldSequence h then "[" ++ ", ".intercalate (withSkipped h ms parts) ++ "]" else
    if parts.isEmpty then "()" else
    let text := ", ".intercalate parts ++ (if parts.length == 1 then "," else "")
    if inner then "(" ++ text ++ ")" else text

/-- The text `p` of a pattern, in parentheses when its first part has a word
of its own, which would be that of the whole pattern without them. -/
def wholePattern (p : String) : String :=
  if p.startsWith "var " || p.startsWith "ref " then "(" ++ p ++ ")" else p

/-- The word before the whole pattern of the statements `ms`, and how it
binds: as the first of an assignment, a `var` and a `ref` that a part has. -/
def patternWord (ms : List Stmt) : String × PatternKind :=
  let bound := ms.filter fun
    | .decl x .. => !isUnpacked x && !isHeldSequence x
    | s => !(s matches .expr _)
  let late := bound.any (· matches .assign (.deref _ (.call "$late" _)) _)
  let early := bound.any fun
    | .assign (.deref x e) _ => x.startsWith "$ref" && !(e matches .call "$late" _)
    | s => s matches .assign (.var _) _
  if early then ("", .assign)
  else if bound.any (· matches .decl ..) then ("var ", .var)
  else if bound.any (· matches .refDecl ..) then ("ref ", .ref) else if late then ("var ", .var) else ("", .assign)

/-- The text of `var a, b: T`, `ref a, b` or `a, b`, whose pattern is the
statements `ms`. -/
def unpackTarget (ms : List Stmt) (h : Name) (t : Ty) : String :=
  let (word, kind) := patternWord ms
  word ++ wholePattern (patternText kind ms false unpackDepth h) ++ (if t == .unknown then "" else ": " ++ tyText t)

/-- The text of `unpackTarget` with the value `e`. -/
def unpackText (ms : List Stmt) (h : Name) (t : Ty) (e : Expr) : String :=
  unpackTarget ms h t ++ " = " ++ exprText 0 e

/-- The target of the statement `s` that stores the value of a chain
(`chainedName`), before the statements `rest`, if it does. -/
def chainTarget? (s : Stmt) (rest : List Stmt) : Option String :=
  let typed (x : String) (t : Ty) := x ++ if t == .unknown then "" else ": " ++ tyText t
  match s, rest with
  | .decl x t (some e), rest => if e != chainedValue then none else
    if x == unpackName || x == sequenceName then some (unpackTarget (patternSplit rest).1 x t) else
    match rest with
    | .assign p (.transfer (.var "$typed")) :: _ => some (typed (placeText p) t)
    | _ => some (typed ("var " ++ x) t)
  | .refDecl x e, _ => if e == chainedValue then some ("ref " ++ x) else none
  | .assign p e, _ => if e == chainedValue then some (placeText p) else none
  | .discard e, _ => if e == chainedValue then some "_" else none
  | _, _ => none

/-- The targets of the statements `ss` at the start of which those of a chain
stand, up to the first that is no pattern, the last written first. -/
def chainTargets : List Stmt → List String
  | [] => []
  | s :: rest => match chainTarget? s rest with
    | some x => x :: if s matches .decl "$unlist" .. then chainTargets rest else []
    | none => if (patternOwner? s).isSome then chainTargets rest else []

/-- The type of names that are declared together, with one type that is not that of a
tuple of as many (`unboundStmts`). -/
def misfitTy : Ty := Check.indexErrorType (.typeMismatch .unknown .unknown)

/-- The type of the error of `comptime _[a: Int] = e`, which declares no constant (`discardSubscript`). -/
def discardedTy : Ty := Check.indexErrorType (.immutablePlace (.var "_"))

/-- The lines at the depth `d` of the statement `s` of a pattern, before the
statements `rest`, if it is one: those of the whole pattern stand on the
line of the tuple that it takes apart, or in the head of a `for`. A place
with a type and its value are two statements too (`typedName`), and so are
the place that a `for` stores into (`targetName`), a place of which only the type is
written (`mutableCall`), names whose one type is not that of a tuple of as many, and a `_` with parameters
that is no constant (`discardedTy`).
A chain with a list pattern stands on the line of its value (`chainTargets`). -/
def patternLines (d : Nat) (s : Stmt) (rest : List Stmt) : Option (List String) :=
  if (chainTarget? s rest).isSome then some [] else
  match s, rest with
  | .decl "$chained" _ (some e), rest =>
    some (line d (" = ".intercalate ((chainTargets rest).reverse ++ [exprText 0 e])))
  | .decl "$unpack" t (some e), rest => some (line d (unpackText (patternSplit rest).1 unpackName t e))
  | .decl "$unlist" t (some e), rest => some (line d (unpackText (patternSplit rest).1 sequenceName t e))
  | .decl "$typed" t (some e), .assign p _ :: _ =>
    some (line d (placeText p ++ ": " ++ tyText t ++ " = " ++ exprText 0 e))
  | .decl "_" t none, .expr (.call "$mutable" [.place p]) :: _ => some (line d (placeText p ++ ": " ++ tyText t))
  | .decl c .unknown (some e), .discard (.place (.var x)) :: .decl "_" t none :: _ =>
    if c == constMark ++ x && t == discardedTy then some (line d ("comptime " ++ x ++ "[n: Int] = " ++ exprText 0 e)) else none
  | .discard (.place _), .decl "_" t none :: _ => if t == discardedTy then some [] else none
  | .decl "_" t none, .decl "_" u none :: _ =>
    if u == misfitTy then some (line d ("var _, _: " ++ tyText t)) else none
  | .decl "_" t none, _ => if t == misfitTy || t == discardedTy then some [] else none
  | .expr (.call "$mutable" _), _ => some []
  | .assign _ (.transfer (.var "$typed")), _ | .assign _ (.place (.var "$target")), _
  | .refDecl "$place" _, _ => some []
  | s, _ => (patternOwner? s).map fun _ => []

end MojoGrimoire.Print
