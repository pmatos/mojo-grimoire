import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Decorator
import MojoGrimoire.Core.Held
import MojoGrimoire.Core.Keywords
import MojoGrimoire.Core.Raising

/-!
Functions inside functions, and what they capture (#937).

A `def` in a block with no capture list declares a plain function. With a
list in braces, `def f(a: Int) {imm x, var y} -> Int`, it makes a closure: a
value with the variables that the list names, or that the body uses where the
list gives a default. `lambda (a: Int) {imm}: e` is an expression with such a
value.

No program that runs holds one of these: each is replaced by a struct and its
method `__call__` (`MojoGrimoire.Comptime`). Until then a `def` in a block is
an `if` whose condition is a marked call that holds the head, and a `lambda`
a marked call that holds its head and its body.

A function type that is not `thin`, `def(Int) -> Int`, is a trait of
the values that a call takes so. It is named by its text.
-/

namespace MojoGrimoire.Core

/-- An entry of a capture list: how it captures, `imm`, `mut`, `ref` or `var`,
with `^` for a move, and what it names. An entry that names nothing is
the default for the variables that the body uses. -/
structure Capture where
  mode : Name
  target : Option Expr := none
  deriving BEq

/-- The head of a function inside a function: its name, its parameters in
brackets and its claims, its parameters with their default values and
markers, whether it is declared `raises` and with which errors, its capture list
if it has one, its result, and its decorators. A `lambda` may leave out the type of its result and of a
parameter, which are `unknown` then. Its number in the program is 0 until it has one
(`MojoGrimoire.Comptime.withClosureNumbers`). -/
structure NestedHead where
  name : Name
  brackets : List CtParam := []
  claims : List Expr := []
  params : List Param := []
  defaults : List (Name × Expr) := []
  markers : Markers := {}
  raises : Raising := .none
  captures : Option (List Capture) := none
  origin : Option (List OriginPart) := none
  result : Ty := .noneType
  decorators : List Decorator := []
  number : Nat := 0
  deriving BEq

/-- What the head `h` says of its parameters in brackets. -/
def NestedHead.sig (h : NestedHead) : CtSig := { params := h.brackets, claims := h.claims }

/-- The names that the head `h` declares: its parameters and those in brackets. -/
def NestedHead.ownNames (h : NestedHead) : List Name := h.params.map (·.name) ++ h.brackets.map (·.name)

/-- The callee that marks the condition which holds the head of a `def` in a
block. -/
def nestedCall : Name := "$def"

/-- What the name of the struct that a closure becomes starts with, before its
number. -/
def closureStart : Name := "closure__c"

/-- Whether `s` names the struct that a closure became. -/
def isClosureName (s : Name) : Bool := s.startsWith closureStart

/-- Whether the parameter `p` is the closure that a call of it runs. The call borrows it read, but the
body may change what it holds (#2504). -/
def Param.isCalledClosure (p : Param) : Bool :=
  p.name == "self" && p.conv == .read && match p.ty with
    | .struct s => isClosureName s
    | _ => false

/-- The name of the struct that a captured reference has as a field of the
closure, `f.x`: Mojo's type `ref[x] T`, whose values have no members. -/
def heldReference : Name := "ref__held"

/-- The name of the parameter that a closure has for the variable `x` that it captures. No program can write it. -/
def capturedName (x : Name) : Name := x ++ "$c"

/-- Whether `x` names such a parameter. -/
def isCapturedName (x : Name) : Bool := x.endsWith "$c"

/-- The callee of a `lambda`: its arguments are its body and its head. -/
def lambdaCall : Name := "$lambda"

/-- The conventions of parameters, by their numbers in a written head. -/
def convOrder : List Conv := [.read, .mutable, .owned, .ref, .out, .deinit]

/-- The kinds of parameters in brackets, by their numbers in a written head. -/
def kindOrder : List CtKind := [.either, .keyword, .inferred, .variadic, .positional]

/-- The parameter `p` as an expression, with its default value. -/
def paramExpr (ds : List (Name × Expr)) (p : Param) : Expr :=
  .call "$param" ([.int (convOrder.idxOf p.conv), .str p.name, typeValue p.ty] ++ (ds.lookup p.name).toList)

/-- The parameter in brackets `p` as an expression. -/
def bracketExpr (p : CtParam) : Expr :=
  .call "$bracket" ([.int (kindOrder.idxOf p.kind), .str p.name, .call "$bounds" (p.bounds.map .str), typeValue p.ty]
    ++ p.default.toList)

/-- What a head declares of its errors, as an expression: the type that it names, or
whether it is declared `raises`; or the text of its `abi`. -/
def raisingExpr : Raising → Expr
  | .error t => typeValue t
  | .abiC => .str "C"
  | .abi text => .str text
  | r => .bool r.any

/-- What `raisingExpr` writes. -/
def exprRaising? : Expr → Option Raising
  | .bool b => some b
  | .str text => some (if text == "C" then .abiC else .abi text)
  | .call "$type" [.list t []] => some (.error t)
  | _ => none

/-- The argument `a` of a decorator as an expression. -/
def decoratorArgExpr : DecoratorArg → Expr
  | .text s => .call "$text" [.str s]
  | .number n => .call "$number" [.int n]
  | .level x => .call "$level" [.str x]
  | .value e => .call "$value" [e]
  | .keyText k s => .call "$keyText" [.str k, .str s]
  | .keyBool k b => .call "$keyBool" [.str k, .bool b]
  | .keyName k x => .call "$keyName" [.str k, .str x]
  | .other xs => .call "$other" (xs.map .str)
  | .keyOther k => .call "$keyOther" [.str k]

/-- The decorator `d` as an expression. -/
def decoratorExpr (d : Decorator) : Expr :=
  .call "$decorator" (.str d.name :: .bool d.args.isSome :: (d.args.getD []).map decoratorArgExpr)

/-- The mark of the number `n` in a written head. -/
def headNumber (n : Nat) : Expr := .call "$nth" [.int n]

/-- The head `h` as the arguments of a marked call, with its decorators last if
it has any, and then its number. -/
def NestedHead.toExprs (h : NestedHead) : List Expr :=
  let count (n : Option Nat) : Expr := .int ((n.map fun (k : Nat) => (k : Int)).getD (-1))
  [.str h.name, .call "$brackets" (h.brackets.map bracketExpr), .call "$claims" h.claims,
    .call "$params" (h.params.map (paramExpr h.defaults)), count h.markers.slash, count h.markers.star,
    raisingExpr h.raises,
    .call "$captures" ((h.captures.getD []).map fun c => .call c.mode c.target.toList), .bool h.captures.isSome,
    .call "$origin" ((h.origin.getD []).map (.str <| heldPart ·)), .bool h.origin.isSome, typeValue h.result] ++
    (if h.decorators.isEmpty then [] else [.call "$decorators" (h.decorators.map decoratorExpr)]) ++
    (if h.number == 0 then [] else [headNumber h.number])

/-- The text of a string literal. -/
def Expr.text? : Expr → Option String
  | .str s => some s
  | _ => none

/-- The parameter that `paramExpr` writes, with its default value. -/
def exprParam? : Expr → Option (Param × Option Expr)
  | .call "$param" (.int c :: .str x :: .call "$type" [.list t []] :: d) => do
    pure (⟨← convOrder[c.toNat]?, x, t⟩, d.head?)
  | _ => none

/-- The parameter in brackets that `bracketExpr` writes. -/
def exprBracket? : Expr → Option CtParam
  | .call "$bracket" (.int k :: .str x :: .call "$bounds" bs :: .call "$type" [.list t []] :: d) => do
    pure { kind := ← kindOrder[k.toNat]?, name := x, bounds := ← bs.mapM Expr.text?, ty := t, default := d.head? }
  | _ => none

/-- The entry of a capture list that `NestedHead.toExprs` writes. -/
def exprCapture? : Expr → Option Capture
  | .call m es => some { mode := m, target := es.head? }
  | _ => none

/-- The argument of a decorator that `decoratorArgExpr` writes. -/
def exprDecoratorArg? : Expr → Option DecoratorArg
  | .call "$text" [.str s] => some (.text s)
  | .call "$number" [.int n] => some (.number n)
  | .call "$level" [.str x] => some (.level x)
  | .call "$value" [e] => some (.value e)
  | .call "$keyText" [.str k, .str s] => some (.keyText k s)
  | .call "$keyBool" [.str k, .bool b] => some (.keyBool k b)
  | .call "$keyName" [.str k, .str x] => some (.keyName k x)
  | .call "$other" xs => (xs.mapM Expr.text?).map .other
  | .call "$keyOther" [.str k] => some (.keyOther k)
  | _ => none

/-- The decorator that `decoratorExpr` writes. -/
def exprDecorator? : Expr → Option Decorator
  | .call "$decorator" (.str name :: .bool given :: args) => do
    let args ← args.mapM exprDecoratorArg?
    pure { name, args := if given then some args else none }
  | _ => none

/-- The decorators that stand after the rest of a written head. -/
def exprDecorators? : List Expr → Option (List Decorator)
  | [] => some []
  | [.call "$decorators" ds] => ds.mapM exprDecorator?
  | _ => none

/-- The head that `NestedHead.toExprs` writes as `es`. -/
def NestedHead.ofExprs? (es : List Expr) : Option NestedHead := do
  let [.str name, .call _ brackets, .call _ claims, .call _ params, .int slash, .int star, raises,
    .call _ captures, .bool closed, .call _ origin, .bool byRef, .call _ [.list result []]] := es.take 12 | none
  let count (n : Int) : Option Nat := if n < 0 then none else some n.toNat
  let params ← params.mapM exprParam?
  let captures ← captures.mapM exprCapture?
  let origin ← origin.mapM fun e => (Expr.text? e).bind heldPart?
  let raises ← exprRaising? raises
  let numbers := (es.drop 12).filterMap fun | .call "$nth" [.int n] => some n.toNat | _ => none
  pure { name, claims, raises, result
         number := numbers.headD 0
         decorators := ← exprDecorators? ((es.drop 12).filter (!· matches .call "$nth" _))
         brackets := ← brackets.mapM exprBracket?
         params := params.map (·.1)
         defaults := params.filterMap fun (p, d) => d.map (p.name, ·)
         markers := { slash := count slash, star := count star }
         captures := if closed then some captures else none
         origin := if byRef then some origin else none }

/-- The statement that stands for the `def` in a block with the head `h` and
the body `body`. -/
def nestedStmt (h : NestedHead) (body : List Stmt) : Stmt :=
  .ifElse (.call nestedCall h.toExprs) body []

/-- The head and the body of the `def` in a block that the statement `s` is, if
it is one. -/
def Stmt.nested? : Stmt → Option (NestedHead × List Stmt)
  | .ifElse (.call "$def" es) body _ => (NestedHead.ofExprs? es).map (·, body)
  | _ => none

/-- The callee that marks the value of a constant of a block that has
parameters in brackets: its arguments are the value and the head. -/
def familyCall : Name := "$family"

/-- The head and the value of the constant with parameters that the value `e`
of a constant of a block stands for, if it does. -/
def localFamily? : Expr → Option (NestedHead × Expr)
  | .call "$family" (e :: head) => (NestedHead.ofExprs? head).map (·, e)
  | _ => none

/-- The `lambda` with the head `h` and the body `body`. -/
def lambdaExpr (h : NestedHead) (body : Expr) : Expr := .call lambdaCall (body :: h.toExprs)

/-- The head and the body of the `lambda` that the expression `e` is, if it is
one. -/
def Expr.lambda? : Expr → Option (NestedHead × Expr)
  | .call "$lambda" (body :: es) => (NestedHead.ofExprs? es).map (·, body)
  | _ => none

end MojoGrimoire.Core
