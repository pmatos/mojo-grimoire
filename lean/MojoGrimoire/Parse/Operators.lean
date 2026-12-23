import MojoGrimoire.Parse.Monad
import MojoGrimoire.Core.Optional

/-!
The operators of the concrete syntax by their level of precedence, and the
types that a program writes with the parameters of `SIMD` (#1331).

A comparison takes operands of the levels `binaryLevels`, loosest first,
each of which associates to the left. `**` binds tighter than a unary
operator on its left and looser than one on its right, and associates to
the right: `-x ** -2` is `-(x ** (-2))`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The comparison operators. -/
def compOps : List (String × BinOp) :=
  [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge), ("==", .eq), ("!=", .ne)]

/-- The additive operators. -/
def addOps : List (String × BinOp) := [("+", .add), ("-", .sub)]

/-- The multiplicative operators. -/
def mulOps : List (String × BinOp) := [("*", .mul), ("//", .floorDiv), ("%", .mod), ("/", .div)]

/-- The operators of one level of precedence. -/
abbrev OpLevel := List (String × BinOp)

/-- The levels between the comparisons and the unary operators, loosest
first. -/
def binaryLevels : List OpLevel :=
  [[("|", .bitOr)], [("^", .bitXor)], [("&", .bitAnd)],
   [("<<", .shiftLeft), (">>", .shiftRight)], addOps, mulOps]

/-- The power operator. -/
def powOps : OpLevel := [("**", .pow)]

/-- The augmented assignment operators. -/
def augOps : List (String × BinOp) :=
  ((binaryLevels.flatten ++ powOps).map fun (s, op) => (s ++ "=", op))

/-- The callee of the augmented assignment of the operator `op`, as the
parser reads it, for inference to replace. -/
def augCallee (op : BinOp) : Name :=
  ((augOps.find? (·.2 == op)).map (·.1)).getD "+="

/-- The operator among `ops` that the next token is, read if it is there. -/
def acceptOp (ops : List (String × BinOp)) : P (Option BinOp) := do
  match ← peek with
  | some (.sym s) => match ops.lookup s with
    | some op => let _ ← next; pure (some op)
    | none => pure none
  | _ => pure none

/-- The callee of `is` or `is not`, read if the operator is there. -/
def acceptIs : P (Option Name) := do
  unless ← acceptKw "is" do return none
  if ← acceptKw "not" then pure (some isNotCall) else pure (some isCall)

/-- The float literal `d` as an expression: its exact number. -/
def floatLiteral (d : Decimal) : P Expr :=
  match d.value? with
  | some q => pure (.num (.literal (.finite q)))
  | none => fail "a float literal with an exponent of that size"

/-- Whether `x` is a type whose parameters name a number type:
`Scalar[DType.int8]` or `SIMD[DType.int8, 4]`. -/
def isSimdName (x : Name) : Bool := x == "Scalar" || x == "SIMD"

/-- Reads a member of `DType`, `DType.int8` or `.int8`, a parameter of
`x`. -/
def dtypeArgument (x : Name) : P NumTy := do
  if (← peek) == some (.ident "DType") then let _ ← next
  unless ← acceptSym "." do fail s!"a parameter of `{x}` other than `DType.` and a name"
  let .ident field ← next | fail "expected a name"
  let some t := NumTy.ofDType? field | fail s!"a scalar of `DType.{field}`"
  pure t

/-- Reads the number of lanes of a vector. -/
def lengthArgument : P Nat := do
  let .int n ← next | fail "a number of lanes that is not written as one"
  pure n

/-- Reads the name `x` of a parameter and its `=`, if they are there. -/
def acceptParameter (x : Name) : P Bool := do
  if (← peek) == some (.ident x) && (← peek2) == some (.sym "=") then
    let _ ← next
    let _ ← next
    pure true
  else pure false

/-- Reads the parameters after the name `x`, `Scalar` or `SIMD`, and gives
the type that it names, which has one lane for `Scalar`. It fails for a type
whose lanes the model has no values of, and for one whose parameters are not
written out (`MojoGrimoire.Comptime.vectorApplied`). -/
def simdArguments (x : Name) : P VectorTy := do
  expectSym "["
  if ← acceptParameter "length" then
    let n ← lengthArgument
    expectSym ","
    let _ ← acceptParameter "dtype"
    let t ← dtypeArgument x
    expectSym "]"
    return ⟨t, n⟩
  let _ ← acceptParameter "dtype"
  let t ← dtypeArgument x
  let mut n := 1
  if x == "SIMD" then
    expectSym ","
    let _ ← acceptParameter "length"
    n ← lengthArgument
  expectSym "]"
  pure ⟨t, n⟩

/-- Reads the parameters after the name `x`, `Scalar` or `SIMD`, and gives
the name of the type. Where they are not written out, `text` reads their
text. -/
def simdTypeName (x : Name) (text : P String) : P Name := do
  match (simdArguments x).run (← get) with
  | .ok (v, st) => set st; pure v.name
  | .error _ => return x ++ (← text)

end MojoGrimoire.Parse
