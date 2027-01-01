import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.NumberCalls

/-!
Which operands are constants: values that are known at compile time, and
live in no place that a transfer could move out of (#1600). A constant is a
literal, or an operator or a conversion of constants that Mojo computes while
it compiles the program. The rest are calls of functions, which give a value
of their own.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The constants, by what they are made of: `None`, a text, an integer
literal, a floating-point one, a truth value, and a number of the type that a
conversion names. -/
inductive ConstantKind where
  | none
  | text
  | int
  | float
  | bool
  | typed (type : NumTy)
  deriving DecidableEq, Repr

/-- The type of a number that a conversion made. -/
def ConstantKind.type? : ConstantKind → Option NumTy
  | .typed t => some t
  | _ => Option.none

/-- The constant that `op` makes of two numbers of the kinds `a` and `b`,
if Mojo computes it at compile time. A quotient rounded down, a remainder and
a power of a number that a conversion made are calls, as is a power of a
floating-point literal. -/
def numbersConstant (op : BinOp) (a b : ConstantKind) : Option ConstantKind :=
  let type := a.type? <|> b.type?
  let typed := type.isSome
  let float := a == .float || b == .float
  if a == .none || b == .none || op == .and || op == .or then failure
  else if typed && (op == .floorDiv || op == .mod || op == .pow) || float && op == .pow then failure
  else if compares op then some .bool
  else if let some t := type then some (.typed t)
  else if float || op == .div then some .float
  else some .int

/-- Whether `e` is an index that the compiler computes itself, as the program writes it (`foldedIndex?`) or as inference
leaves it (`foldedOperation`), or the number of one, `Int(mlir_value=i)` (#2505). -/
def constantIndex (e : Expr) : Bool :=
  let isIndex (e : Expr) := (foldedIndex? 100 e).isSome || match e with
    | .call f [_, _, _] => f == mlirFolded
    | .call f [.call g _] => f == machineIndexName && (numberCall? g).any (·.1 == indexMark ++ foldedOperation)
    | _ => false
  match e with
  | .call f [a] => if f == mlirValueOf || f == indexValueName then isIndex a else isIndex e
  | e => isIndex e

/-- The constant that a conversion to the type `t` makes of the constant `k`: a number that already has
another type is converted by a call. -/
def convertedKind (t : NumTy) (k : ConstantKind) : Option ConstantKind :=
  if k == .int || k == .typed t then some (.typed t) else none

/-- The constant that the operand `e` is, if it is one. Texts are only
joined by `+`: any other operator on one is a call. A number type converts
an integer constant (`convertedKind`), and an index is as constant as its number. -/
def constantKind : Expr → Option ConstantKind
  | .place (.var "None") | .call "$none" [] => some .none
  | .str _ => some .text
  | .int _ => some .int
  | .bool _ => some .bool
  | .num x => if x matches .literal _ then some .float else some (.typed x.ty)
  | .unary (.cast t) e => do
    let k ← constantKind e
    if k == .float || k == .bool then some k else convertedKind t k
  | .unary op e => do
    let k ← constantKind e
    if k == .text || k == .none then failure
    else if op == .not then some .bool else some k
  | .binary op a b => do
    let a ← constantKind a
    let b ← constantKind b
    if a == .text || b == .text then
      if a == b && op == .add then some .text else failure
    else numbersConstant op a b
  | .call f [e] => do
    if constantIndex (.call f [e]) then return .typed (.int .int)
    if f == machineIndexName || f == indexValueName || f == mlirValueOf then
      let k ← match e with
        | .call "Int" [e] | .unary (.cast (.int .int)) e => constantKind e
        | e => constantKind e
      return ← if k == .int || k.type?.isSome then some (.typed (.int .int)) else none
    convertedKind (← NumTy.ofName? f) (← constantKind e)
  | .call f [a, b] => do
    let a ← constantKind a
    let b ← constantKind b
    if f == literalOperatorCallee "__add__" && a == .text && b == .text then some .text else failure
  | e => if constantIndex e then some (.typed (.int .int)) else failure

mutual

/-- The expression `e` with each call `f(mlir_value=i)` as the number of the index `i`. It is one if `f` turns out to name
`Int` (#2505), which the parser does not know where it reads the call. -/
def withIndexNumbers : Expr → Expr
  | .unary op a => .unary op (withIndexNumbers a)
  | .binary op a b => .binary op (withIndexNumbers a) (withIndexNumbers b)
  | .method (.deref x e) m [] => .method (.deref x (withIndexNumbers e)) m []
  | .call f args => match args with
    | [.call k [i]] =>
      if keywordName? k == some "mlir_value" then .call mlirValueOf [withIndexNumbers i] else .call f [.call k [withIndexNumbers i]]
    | args => .call f (listWithIndexNumbers args)
  | e => e

/-- The expressions `es`, each as `withIndexNumbers` gives it. -/
def listWithIndexNumbers : List Expr → List Expr
  | [] => []
  | e :: es => withIndexNumbers e :: listWithIndexNumbers es

end

/-- Whether `e` is a constant (`constantKind`). -/
def constantOperand (e : Expr) : Bool := (constantKind e).isSome

/-- Whether an operand of the constant `e` is an operation on indices that the compiler computes itself. -/
def holdsFolded : Expr → Bool
  | .unary _ a => holdsFolded a
  | .binary _ a b => holdsFolded a || holdsFolded b
  | .call f [a] => (numberCall? f).any (·.1 == indexMark ++ foldedOperation) || holdsFolded a
  | _ => false

/-- Whether `p` is where the value of a constant stands, or a member of one. -/
def constantPlace : Place → Bool
  | .deref _ e => constantOperand e
  | .field p _ | .index p _ | .transferred p => constantPlace p
  | _ => false

end MojoGrimoire.Check
