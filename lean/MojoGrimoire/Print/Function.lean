import MojoGrimoire.Parse.WithForm
import MojoGrimoire.Print.Chain
import MojoGrimoire.Print.Pattern

/-!
Printing statements and functions, with their decorators
(`MojoGrimoire.Print.Source`).
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The lines at the depth `d` of the decorators `ds`, where the names in `constants` are
those of constants. -/
def shownDecorators (d : Nat) (ds : List Decorator) (constants : List Name := []) : List String :=
  (ds.filter (· != unfitBody)).flatMap fun a => line d (decoratorText constants a)

/-- The lines `ls` of a function with the decorators `ds`, after those of `ds`. The body
of an `@unavailable` one is `...` when it fits. -/
def withDecorators (d : Nat) (ds : List Decorator) (ls : List String) (constants : List Name := []) : List String :=
  let dots := ds.any (·.name == "unavailable") && !ds.contains unfitBody
  shownDecorators d ds constants ++ if dots then ls.take 1 ++ line (d + 1) "..." else ls

/-- The text of the head of the `def` in a block, up to its `:`. -/
def nestedText (h : NestedHead) : String :=
  let (slash, star) := match h.toExprs with
    | _ :: _ :: _ :: _ :: slash :: star :: _ => (slash, star)
    | _ => (.int (-1), .int (-1))
  let result := if h.result == .noneType && h.origin.isNone then "" else
    headResultText ((h.origin.getD []).map (.str <| heldPart ·)) h.origin.isSome (tyText h.result)
  "def " ++ h.name ++ bracketsText { params := h.brackets } ++ "(" ++
    markedText slash star (h.params.map fun p => exprText 0 (paramExpr h.defaults p)) ++ ")" ++
    raisingText h.raises ++
    capturesText h.captures.isSome ((h.captures.getD []).map fun c => (.call c.mode [], exprText 0 (.call c.mode c.target.toList))) ++
    claimedText result { claims := h.claims }

/-- The text of the target of a `with` that the statements `taken` bind
(`bindEntered`), after its manager: nothing when the program names none. -/
def targetText : List Stmt → String
  | .decl "$unpack" _ _ :: ms =>
    let (word, kind) := patternWord ms
    " as " ++ word ++ patternText kind (patternSplit ms).1 true unpackDepth unpackName
  | .decl "$stored" _ _ :: .assign p _ :: _ => " as " ++ placeText p
  | .decl x _ _ :: _ => if x == enteredName then "" else " as " ++ x
  | .refDecl x _ :: _ => " as ref " ++ x
  | _ => ""

/-- The text of the head of a `with`, after its keyword: the manager and its
target, from the statements `held` that it holds (`withForm`). -/
def withText : List Stmt → String
  | [.ifElse (.call "$within" (.place m :: _)) taken _] => placeText m ++ targetText taken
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
    let handler := handlerLines d b
    match a with
    | [.ifElse (.call "$success" []) body success] =>
      line d "try:" ++ blockLines (d + 1) body ++ handler ++
        line d "else:" ++ blockLines (d + 1) success
    | a => line d "try:" ++ blockLines (d + 1) a ++ handler
  | .ifElse (.call "$else" []) a b => stmtsLines d a ++ line d "else:" ++ blockLines (d + 1) b
  | .ifElse (.call "$with" []) held _ => line d ("with " ++ withText held ++ ":") ++ withLines d held
  | .ifElse (.call "$ctif" [.call "$guard" [c]]) _ b =>
    line d ("comptime guard " ++ exprText 0 c ++ " else:") ++ blockLines (d + 1) b
  | .ifElse (.call "$ctif" [c]) a b =>
    line d ("comptime if " ++ conditionText c a ++ ":") ++ blockLines (d + 1) a ++ elseLines true d b
  | .ifElse (.call "$match" [e]) cases _ => line d ("match " ++ exprText 0 e ++ ":") ++ stmtsLines (d + 1) cases
  | .ifElse (.call "$ctmatch" [e]) cases _ =>
    line d ("comptime match " ++ exprText 0 e ++ ":") ++ stmtsLines (d + 1) cases
  | .ifElse (.call "$of" [p]) body _ => line d (caseText p body) ++ blockLines (d + 1) body
  | .ifElse (.call "$guard" [c]) _ b => line d ("guard " ++ exprText 0 c ++ " else:") ++ blockLines (d + 1) b
  | .ifElse c@(.call "$def" es) a _ => match NestedHead.ofExprs? es with
    | some h => withDecorators d h.decorators (line d (nestedText h ++ ":") ++ blockLines (d + 1) a)
    | none => line d ("if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a
  | .ifElse c a b => line d ("if " ++ conditionText c a ++ ":") ++ blockLines (d + 1) a ++ elseLines false d b
  | .whileLoop (.call "$ctfor" [source]) (.decl x _ none :: body) =>
    line d ("comptime for " ++ x ++ " in " ++ exprText 0 source ++ ":") ++ blockLines (d + 1) body
  | .whileLoop c@(.call f [source]) (s@(.decl x _ none) :: body) =>
    match loopBinding? f with
    | some b =>
      -- A suite of skipped string literals has no statements, unlike `pass`.
      let (ms, own) := if isUnpacked x || isHeldSequence x then patternSplit body
        else if x == targetName then body.splitAt (if body matches .refDecl "$place" _ :: _ then 2 else 1) else ([], body)
      let kind : PatternKind := if b == .var then .var else .ref
      let (ms, own) : List Stmt × List Stmt := match x, body with
        | "$target", .discard e :: .decl "_" _ none :: rest => ([.discard e], rest)
        | _, _ => (ms, own)
      let x := if isUnpacked x || isHeldSequence x then wholePattern (patternText kind ms false unpackDepth x)
        else if x == targetName then (match ms with
          | .refDecl _ e :: _ => parenIf (e matches .place (.deref _ (.call ..))) (exprText 0 e)
          | .discard e :: _ => "(" ++ exprText 0 e ++ ")"
          | .assign p _ :: _ => placeText p
          | _ => "") else x
      line d ("for " ++ b.keyword ++ x ++ " in " ++ exprText 0 source ++ ":") ++
        (if own.isEmpty then line (d + 1) "\"\"" else if ms matches [.discard _] then stmtsLines (d + 1) body 2
          else blockLines (d + 1) body)
    | none => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) (s :: body)
  | .whileLoop c body => line d ("while " ++ conditionText c body ++ ":") ++ blockLines (d + 1) body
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

/-- The lines of the handlers `b` of a `try` at the depth `d`: those that name a type and those that others follow stand
each in the first branch of its own head. -/
def handlerLines (d : Nat) (b : List Stmt) : List String :=
  match b with
  | [.ifElse (.call "$except" ts) a rest] =>
    let head := "except" ++ String.join ((operandTypes ts).map fun t => " " ++ tyText t)
    (match a with
      | .decl x _ (some (.call "$caught" [])) :: body =>
        line d (head ++ " as " ++ x ++ ":") ++ blockLines (d + 1) body
      | a => line d (head ++ ":") ++ blockLines (d + 1) a) ++
      if rest.isEmpty then [] else handlerLines d rest
  | .decl x _ (some (.call "$caught" [])) :: body =>
    line d ("except " ++ x ++ ":") ++ blockLines (d + 1) body
  | b => line d "except:" ++ blockLines (d + 1) b
termination_by (sizeOf b, 2)

/-- The lines of the `else` block `b` of an `if` at the depth `d`: none
when it is empty, and an `elif` when it holds one `if` alone, a `comptime
if` as the `if` before it when `ct` holds. -/
def elseLines (ct : Bool) (d : Nat) : List Stmt → List String
  | [] => []
  | [s@(.ifElse (.call "$try" []) _ _)] | [s@(.ifElse (.call "$finally" []) _ _)]
  | [s@(.ifElse (.call "$else" []) _ _)]
  | [s@(.ifElse (.call "$def" _) _ _)] =>
    line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse (.call "$match" _) _ _)] | [s@(.ifElse (.call "$ctmatch" _) _ _)]
  | [s@(.ifElse (.call "$guard" _) _ _)] | [s@(.ifElse (.call "$guardcase" _) _ _)]
  | [s@(.ifElse (.call "$ctif" [.call "$guard" _]) _ _)] | [s@(.ifElse (.call "$ctif" [.call "$guardcase" _]) _ _)] =>
    line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse (.call "$ctif" [c]) a b)] =>
    if ct then line d ("elif " ++ conditionText c a ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
    else line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse c a b)] =>
    if ct then line d "else:" ++ stmtLines (d + 1) s
    else line d ("elif " ++ conditionText c a ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
  | b => line d "else:" ++ blockLines (d + 1) b
termination_by b => (sizeOf b, 2)

/-- The lines of a block at the depth `d`. An empty block, which no program
writes, is `pass`. -/
def blockLines (d : Nat) : List Stmt → List String
  | [] => line d "pass"
  | s :: rest => stmtsLines d (s :: rest) ++ (if (s :: rest).all onPatternLine then line d "\"\"" else [])
termination_by b => (sizeOf b, 1)

/-- The lines of the statements `ss` at the depth `d` but the first `skip`, which the
line of a chain before them says (`chainText?`). -/
def stmtsLines (d : Nat) (ss : List Stmt) (skip : Nat := 0) : List String :=
  match ss with
  | [] => []
  | .ifElse c@(.call "$guardcase" _) _ b :: rest =>
    line d ("guard " ++ conditionText c rest ++ " else:") ++ blockLines (d + 1) b ++ stmtsLines d rest
  | .ifElse (.call "$ctif" [c@(.call "$guardcase" _)]) _ b :: rest =>
    line d ("comptime guard " ++ conditionText c rest ++ " else:") ++ blockLines (d + 1) b ++ stmtsLines d rest
  | s :: rest =>
    if skip > 0 then stmtsLines d rest (skip - 1) else
    if let some (text, n) := chainText? (s :: rest) then line d text ++ stmtsLines d rest (n - 1) else
    (if onPatternLine s then [] else (patternLines d s rest).getD (stmtLines d s)) ++ stmtsLines d rest
termination_by (sizeOf ss, 0)
end

/-- The text of the place `o` of an origin: an origin parameter by its name. -/
def refPartText (o : OriginPart) : String :=
  match originName? o.root with
  | some x => if o.bare.steps.isEmpty then x else x ++ ".origin"
  | none => originPartText o

/-- Whether the type of the parameter `p`, the `self` that an initializer makes, only says which
parameters give it its origins, as `ref [Self.o] r` does, by `refs`. Without the type it is the same. -/
def impliedSelf (refs : List (Name × List OriginPart)) (p : Param) : Bool :=
  let own (o : OriginPart) := (originName? o.root).any (·.startsWith "Self.")
  p.conv == .out && p.name == "self" && match p.ty with
    | .struct s =>
      let places := (heldParts s).2.flatMap (·.2.places)
      places.any (refs.lookup ·.root |>.isSome) && places.all fun q => own q || (refs.lookup q.root).any (·.any own)
    | _ => false

/-- The text of a parameter. A `read` parameter named `imm`, `mut`, `out`,
`deinit` or `read` is written with `imm` to distinguish its name
from a convention (including the removed `read`). A missing annotation on a later method parameter
stays absent so that it remains an invalid type, and one that says nothing new (`impliedSelf`) is not written. One whose reference has an origin of its own, in `refs`, is written
`ref [o] x: T`. -/
def paramText (refs : List (Name × List OriginPart)) (p : Param) : String :=
  let own := if p.conv matches .ref | .mutable then refs.lookup p.name else none
  (own.elim (paramConvText p.conv p.name) fun os =>
    "ref [" ++ ", ".intercalate (os.map refPartText) ++ "] ") ++ p.name ++
    (if p.ty == .unknown || impliedSelf refs p then "" else ": " ++ tyText p.ty)

/-- The text of the result of a function: `-> ref [o₁, …] T` for one that
returns a reference, `-> Span[T, o.origin]` for one that returns a
view of what `o` views, or `-> StringSpan[o.origin]` for a view of a text, nothing for
one that returns `None`, and `-> T` otherwise. The parameters of an origin
that have a part of the rest for their own, in `refs`, are not written. -/
def resultText (refs : List (Name × List OriginPart)) (fd : FunDecl) : String :=
  let view (o : Name) := fd.params.any fun p => p.name == o && p.ty matches .listIter _ (.view _)
  let given (o : OriginPart) := if o.steps.isEmpty && view o.root then o.root ++ ".origin" else
    match originName? o.root with
    | some x => if fd.params.any (·.name == x) then x ++ ".origin" else x
    | none => originPartText o
  -- A view has the origin of another one, or one that names no variable. A place that `origin_of` names is in
  -- the type itself (`originText`).
  let viewed (os : List OriginPart) := ", ".intercalate <| os.map fun o =>
    if (originName? o.root).isSome || Check.isOriginName o.root then given o else o.root ++ ".origin"
  let shared (os : List OriginPart) (o : OriginPart) := (refs.lookup o.root).any
    (·.all fun p => os.any fun q => q.root != o.root && p.within q)
  let origin := fd.origin.map fun os => os.filter (!shared os ·)
  match origin, fd.result with
  | some os, .listIter (.struct "$text") _ => " -> StringSpan[" ++ viewed os ++ "]"
  | some os, .listIter t (.view _) => " -> Span[" ++ tyText t ++ ", " ++ viewed os ++ "]"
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
  let star := if special then some 1 else (m.written fd.params).star
  -- Of two parameters with one name, the last ones have the default values.
  let given (p : Param) (i : Nat) := (ds.filter (·.1 == p.name)).reverse[(fd.params.drop (i + 1)).countP (·.name == p.name)]?
  let ps := fd.params.zipIdx.flatMap fun (p, i) =>
    (if star == some i then ["*"] else []) ++
      [paramText m.refs p ++ ((given p i).elim "" (" = " ++ exprText 0 ·.2))] ++
      (if m.slash == some (i + 1) then ["/"] else [])
  line d ("def " ++ name ++ bracketsText sig ++ "(" ++ ", ".intercalate ps ++ ")" ++
    raisingText fd.raises ++ claimedText (resultText m.refs fd) sig ++ ":") ++ blockLines (d + 1) fd.body

/-- The lines at the depth `d` of the decorators that `prog` keeps for the
declaration under `key`, the `i`th of its name. -/
def decoratorLines (prog : Program) (d : Nat) (key : Name) (i : Nat := 0) : List String :=
  shownDecorators d ((prog.decorators.lookup (overloadName key i)).getD []) (constantNames prog)

/-- The lines `ls` of the function under `key`, the `i`th of its name, after those of
its decorators. -/
def decoratedLines (prog : Program) (d : Nat) (key : Name) (i : Nat) (ls : List String) : List String :=
  withDecorators d ((prog.decorators.lookup (overloadName key i)).getD []) ls (constantNames prog)

end MojoGrimoire.Print
