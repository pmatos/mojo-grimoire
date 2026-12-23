import MojoGrimoire.Check.Env

/-!
The types and constant values of operators, which the checker gives the
operands of a unary or a binary operator, and the indices that Mojo
computes when it compiles the program. The type of a binary operator's
result, whatever its operands, is also what inference gives it, but for
`and` and `or` on two operands of the same type that they give
(`testedSame`, #187). A `Bool`
compared with an empty literal is a type mismatch, found from the forms
of the operands before they are read (#286). The compiler checks the
operand count and any result requirement when it resolves an operator
method's signature (`operatorMisfit`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a value of type `t` has the method `m`, of those that the
model's operators and calls need. A struct has those it declares; the
defaults of its traits are supplied before inference (#194). A String
has the stored-value operations, and a literal its own members
(`literalHasMember`, #238). -/
def hasMethod (prog : Program) (t : Ty) (m : Name) : Bool :=
  match t with
  | .num _ => m != "__call__"
  | .string => (StringOp.ofMethod m).isSome
  | .bool => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__", "__bool__", "__and__",
      "__or__", "__xor__"].contains m
  | .list _ => ["__add__", "__mul__", "__eq__", "__ne__", "__bool__"].contains m
  | .array .. => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__"].contains m
  | .struct s => (findStruct prog s).any fun sd => (findMethod sd m).isSome
  | .listIter _ (.view _) => ["__eq__", "__ne__", "__bool__"].contains m
  | .noneType | .unknown | .listIter .. => false
  | .fn .. => m == "__call__"
  | .str _ => literalHasMember m

/-- The error of a use of the method `m`, which a value of the type `t` lacks:
`missingMethod`. The name of a type that has `m` is no value of that type, which
is a mismatch of the method's `self`, unless `m` has several overloads, as the
equality of a `String` has: then none fits (#1597). -/
def lackedMethod (prog : Program) (t : Ty) (m : Name) : CheckError :=
  match typeValueOf? t with
  | some .string => if ["__eq__", "__ne__"].contains m then .noMatchingMethod m
    else if hasMethod prog .string m then .typeMismatch .string t else .missingMethod t m
  | some u => if hasMethod prog u m then .typeMismatch u t else .missingMethod t m
  | none => .missingMethod t m

/-- The method that the binary operator `op` calls: on its left operand,
or `__bool__` on each operand of `and` and `or`. -/
def binaryMethod : BinOp → Name
  | .add => "__add__"
  | .sub => "__sub__"
  | .mul => "__mul__"
  | .floorDiv => "__floordiv__"
  | .mod => "__mod__"
  | .div => "__truediv__"
  | .pow => "__pow__"
  | .bitAnd => "__and__"
  | .bitOr => "__or__"
  | .bitXor => "__xor__"
  | .shiftLeft => "__lshift__"
  | .shiftRight => "__rshift__"
  | .lt => "__lt__"
  | .le => "__le__"
  | .gt => "__gt__"
  | .ge => "__ge__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the reflected binary operator `op` calls on its right
operand. -/
def reflectedMethod : BinOp → Name
  | .add => "__radd__"
  | .sub => "__rsub__"
  | .mul => "__rmul__"
  | .floorDiv => "__rfloordiv__"
  | .mod => "__rmod__"
  | .div => "__rtruediv__"
  | .pow => "__rpow__"
  | .bitAnd => "__rand__"
  | .bitOr => "__ror__"
  | .bitXor => "__rxor__"
  | .shiftLeft => "__rlshift__"
  | .shiftRight => "__rrshift__"
  | .lt => "__gt__"
  | .le => "__ge__"
  | .gt => "__lt__"
  | .ge => "__le__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the unary operator `op` calls on its operand. -/
def unaryMethod : UnOp → Name
  | .neg => "__neg__"
  | .pos => "__pos__"
  | .not | .truth => "__bool__"
  | .cast _ => "__init__"
  | .invert => "__invert__"

/-- Whether a value of the type `t` is tested by the `__bool__` that the
model gives it, beside a `Bool`: a number, a `String`, a list (#187) or a
view (#1225). -/
def builtinTested (t : Ty) : Bool :=
  t == .string || t matches .num _ | .str _ | .list _ | .listIter _ (.view _)

/-- The type `t`, with a literal taken as the `String` that it becomes
where a value is stored or chosen, as by `and` and `or` (#238). -/
def textual : Ty → Ty
  | .str _ => .string
  | t => t

/-- Whether `and` and `or` on two operands of the type `t` give the
operand that decides, of that type, as the compiler's do: a struct,
which its `__bool__` tests (#191), a number, a `String` or a list (#187). On operands
of different types, they give a `Bool`. -/
def testedSame (t : Ty) : Bool :=
  t matches .struct _ || builtinTested t

/-- The type of `and` or `or` on operands of the types `a` and `b`, when
they give the operand that decides: their shared type, where a literal
is a `String` (`textual`, #238), that passes `testedSame`. -/
def decidingTy (a b : Option Ty) : Option Ty :=
  let a := a.map textual
  if a == b.map textual && a.any testedSame then a else none

/-- Whether `not`, and the test `truth` that inference inserts, take an
operand of the type `t`: a `Bool`, a number, a `String` or a list, whose `__bool__`
the model gives (#187). A struct's `__bool__` is a call that inference
makes. -/
def testable (t : Ty) : Bool :=
  t == .bool || builtinTested t

/-- The type of the result of the operator `op` on operands of types `a` and
`b`. The two operands of arithmetic on numbers have the same type, but the
exponent of `**`, of any number type (#1331, #1028). Whether that type has
the operator is for `binaryConstraint` to say. `and` and `or` on two operands of the same type give it when they
give the operand that decides (`testedSame`). -/
def binaryTy (op : BinOp) (a b : Ty) : Except CheckError Ty :=
  match op with
  | .lt | .le | .gt | .ge | .eq | .ne => do
    unless a matches .num _ | .bool do throw (.typeMismatch .int a)
    unless b == a do throw (.typeMismatch a b)
    pure .bool
  | .and | .or => do
    if let some t := decidingTy (some a) (some b) then return t
    unless a == .bool do throw (.typeMismatch .bool a)
    unless b == .bool do throw (.typeMismatch .bool b)
    pure .bool
  | _ => do
    unless a matches .num _ || a == .bool && op.isBitwise do throw (.typeMismatch .int a)
    unless b == a || op == .pow && a != .num .bool && b.isNum && b != .num .bool do
      throw (.typeMismatch a b)
    pure a

/-- Whether the operator `op` compares: `<`, `<=`, `>`, `>=`, `==` or
`!=`. -/
def compares (op : BinOp) : Bool :=
  op matches .lt | .le | .gt | .ge | .eq | .ne

/-- Whether `op` computes: any operator but a comparison, `and` and `or`. -/
def computes (op : BinOp) : Bool := !compares op && op != .and && op != .or

/-- Whether the number type `t` has the operator `op`, no comparison, with a
right operand of the number type `u`. A boolean scalar has only the
bitwise operators, and a floating-point type has none on bits. Only a
floating-point type of at least 16 bits has a power whose exponent is of
its own type. A special format has only `*`. -/
def hasOperator (op : BinOp) (t u : NumTy) : Bool :=
  match t with
  | .int _ => op != .pow || u.isInt
  | .bool => op.isBitwise
  | .float f => op.floatOp?.isSome || op == .pow && (u.isInt || u == t && f.width ≥ 16)
  | .special _ => op == .mul

/-- The error of the operator `op` on two numbers of the types `a` and `b`
whose type lacks it (`hasOperator`). The compiler finds it once it builds
the function for the program to call. -/
def binaryConstraint (op : BinOp) (a b : Ty) : Option CheckError :=
  match a, b with
  | .num t, .num u =>
    if computes op && !hasOperator op t u then some (.violatedConstraint a (binaryMethod op)) else none
  | _, _ => none

/-- The error of the comparison `op` of an operand of type `ta` with the
right operand `b`, found before they are read: an empty literal with no
type beside a `Bool` is the argument `rhs` of the `Bool`'s method, which
the compiler cannot convert to a `Bool`, a type mismatch (#286). A
nonempty literal may reach the initializers of `Bool` instead
(`MojoGrimoire.Check.boolRhsMisfit`, #165, #300, #338). -/
def boolLiteralMisfit (op : BinOp) (ta : Option Ty) (b : Expr) : Option CheckError :=
  if compares op && ta == some .bool &&
      b matches .list .unknown [] then some (.typeMismatch .bool .unknown)
  else none

/-- The type of the result of the binary operator `op` on a left operand of
the type `a`: a `Bool` for a comparison, `and` and `or`. Otherwise it is
the type of the operand, and `Int` when that is no number, whose operation
is an error. -/
def binaryResult (op : BinOp) (a : Option Ty) : Ty :=
  if computes op then
    match a with
    | some t@(.num _) => t
    | some .bool => if op.isBitwise then .bool else .int
    | _ => .int
  else .bool

/-- The type of the result of the operator `op` on an operand of type `a`. -/
def unaryTy (op : UnOp) (a : Ty) : Except CheckError Ty :=
  match op with
  | .neg | .pos =>
    if a matches .num _ then pure a
    else throw (.typeMismatch .int a)
  | .not | .truth => if testable a then pure .bool else throw (.typeMismatch .bool a)
  | .invert =>
    if a matches .num _ | .bool then pure a
    else throw (.typeMismatch .int a)
  | .cast t => if a matches .num _ | .bool then pure (.num t) else throw (.noMatchingInit (.num t))

/-- Whether the number type `t` has a conversion from a value of the type
`u`: a `Bool` converts to an integer type, to the boolean scalar and to
`Float64`, and an 8-bit floating-point value to no integer type, nor to
the boolean scalar or the four-bit format. -/
def hasConversion (t : NumTy) : Ty → Bool
  | .bool => !t.isFloat || t == .float .float64
  | .num (.float f) => f.width != 8 || t.isFloat && t != .special .e2m1fn
  | .num _ => true
  | _ => false

/-- The error of the operator `op` on the operand `a` of the type `ta`, a
number or what is converted to one, that the type lacks. The boolean
scalar and the special formats have no sign, a floating-point number has
no `~`, and a float literal converts to a floating-point type alone. -/
def unaryConstraint (op : UnOp) (a : Expr) (ta : Ty) : Option CheckError :=
  let lacking := some (.violatedConstraint ta (unaryMethod op))
  match op, ta with
  | .neg, .num .bool | .neg, .num (.special _) | .pos, .num .bool | .pos, .num (.special _) => lacking
  | .invert, .num (.float _) | .invert, .num (.special _) => lacking
  | .cast t, _ =>
    if hasConversion t ta && (t.isFloat || !(a matches .num (.literal _))) then none else lacking
  | _, _ => none

/-- The value of an index made only of integer literals, negation, inversion, `+`, `-`,
`*`, `//` and `%`: Mojo computes it when it compiles the program, with
`BinOp.arith`, as the interpreter does at run time. -/
def constInt : Expr → Option Int
  | .int k => some k
  | .num x => x.toInt?
  | .unary .neg a => (constInt a).map (- ·)
  | .unary .pos a => constInt a
  | .unary .invert a => (constInt a).map (fun x => -(x + 1))
  | .binary op a b => do
    let f ← op.arith
    pure (f (← constInt a) (← constInt b))
  | _ => none

/-- Whether `e` is made of integer literals, negation, inversion and
arithmetic. Its type is `IntLiteral`, whose operators have several overloads. -/
def intLiteral : Expr → Bool
  | .int _ => true
  | .unary .neg a | .unary .pos a | .unary .invert a => intLiteral a
  | .binary op a b => op.intOp?.isSome && intLiteral a && intLiteral b
  | _ => false

/-- The type that a literal of a number has where nothing gives it another,
`Int` or `Float64`; none for any other expression. The operators of both
kinds of literal have several overloads. -/
def literalNumTy? (e : Expr) : Option Ty :=
  if intLiteral e then some .int
  else if e matches .num (.literal _) then some (.num (.float .float64)) else none

/-- Whether `e` is a literal of a number (`literalNumTy?`). -/
def numLiteral (e : Expr) : Bool :=
  (literalNumTy? e).isSome

/-- The type of the literal `a` on the left of an operator that has several
overloads there: every operator of numbers but `**`. -/
def leftLiteral (op : BinOp) (a : Expr) : Option Ty :=
  (literalNumTy? a).filter fun _ => op != .and && op != .or && op != .pow

/-- The number of operands, `self` among them, that the operator method
`m` takes, for the operator methods that inference calls (#191): two for
a binary, reflected or in-place operator, one for `__neg__`, `__pos__`,
`__bool__` and `__invert__`. -/
def inferredOperatorArity (m : Name) : Option Nat :=
  if ["__neg__", "__pos__", "__bool__", "__invert__"].contains m then some 1
  else if ["__add__", "__sub__", "__mul__", "__floordiv__", "__mod__", "__lt__", "__le__",
      "__gt__", "__ge__", "__eq__", "__ne__", "__radd__", "__rsub__", "__rmul__",
      "__rfloordiv__", "__rmod__", "__iadd__", "__isub__", "__imul__", "__truediv__", "__and__",
      "__or__", "__xor__", "__lshift__", "__rshift__", "__rtruediv__", "__rand__", "__ror__",
      "__rxor__", "__rlshift__", "__rrshift__", "__rpow__", "__itruediv__", "__ifloordiv__",
      "__imod__", "__iand__", "__ior__", "__ixor__", "__ilshift__", "__irshift__"].contains m
    then some 2
  else none

/-- The least and most operands a declaration of `m` may take (#215).
The optional third operand of a power is not allowed on the reflected
method. A name such as `__getitem__` imposes no such bounds. -/
def operatorArity (m : Name) : Option (Nat × Nat) :=
  if m == "__pow__" || m == "__ipow__" then some (2, 3)
  else if ["__await__", "__mlir_i1__"].contains m then some (1, 1)
  else if inPlaceOperator m ||
      ["__matmul__", "__rmatmul__", "__contains__", "__is__", "__isnot__"].contains m
    then some (2, 2)
  else (inferredOperatorArity m).map fun n => (n, n)

/-- The operator names reserved to methods (#1174). The compiler accepts
`__await__` and the in-place names on free functions with the right
signatures. The others require methods even when their operand counts fit. -/
def methodOnlyOperator (m : Name) : Bool :=
  (operatorArity m).isSome && m != "__await__" && !inPlaceOperator m

/-- At first lookup or, if unused, after the functions' bodies (#231),
the compiler counts all parameters except `out` as operands. Only after
the count fits does it check the result. No type in the subset is
`__mlir_type.i1`, the result `__mlir_i1__` requires (#1172). An in-place
method must return nothing, whether by a declared result, a reference
or an `out` parameter (#200). -/
def operatorMisfit (fd : FunDecl) : Option CheckError := do
  let (least, most) ← operatorArity fd.name
  let operands := fd.params.countP (·.conv != .out)
  if operands < least then return .arityMismatch fd.name least operands
  if operands > most then return .arityMismatch fd.name most operands
  if fd.name == "__mlir_i1__" then return .invalidReturn fd.name
  if inPlaceOperator fd.name && (fd.result != .noneType || fd.origin.isSome ||
      fd.resultOut.any (·.ty != .noneType)) then return .invalidReturn fd.name
  none

/-- An invalid receiver, a later input that omits its type, or a
malformed operator signature. Such a declaration must resolve its
signature before it can count as a redefinition (#215, #1128). -/
def repeatMisfit (s : Name) (fd : FunDecl) : Bool :=
  (fd.params.find? (·.conv != .out)).all (·.ty != .struct s) ||
    fd.params.any (·.ty == .unknown) || (operatorMisfit fd).isSome

/-- An invalid second declaration of the method `m` resolves at lookup.
An earlier redefinition takes precedence over a malformed third. -/
def malformedRepeat (prog : Program) (s m : Name) : Option FunDecl :=
  (findStruct prog s).bind fun sd =>
    (sd.methods.filter (·.name == m))[1]?.filter (repeatMisfit s)

/-- Whether a value of the type `t` has an `__invert__`, which `not` on a
struct's `__bool__` test applies to what the test gives (#420): a number
and a `Bool` do, and a struct when it declares it. -/
def invertible (prog : Program) (t : Ty) : Bool :=
  match t with
  | .num _ | .bool => true
  | .struct s => ((findStruct prog s).bind (findMethod · "__invert__")).isSome
  | _ => false

/-- The type of the `__invert__` of a value of the type `t`, which `not` on
a struct's `__bool__` test applies to what the test gives (#420): `~` of
a number gives one of its type, the negation of a `Bool` a `Bool`, and a
struct's `__invert__` its result. A type without one is `missingMethod`,
a wrong operand count is `arityMismatch`, and a method whose
`self` is `mut` needs a place that may change, and what a `__bool__`
gives is a temporary (`immutablePlace`), as the compiler reports it. -/
def invertTy (prog : Program) (t : Ty) : Except CheckError Ty :=
  match t with
  | .bool | .num _ => pure t
  | .struct s =>
    match (findStruct prog s).bind (findMethod · "__invert__") with
    | none => throw (.missingMethod t "__invert__")
    | some fd => do
      if let some err := operatorMisfit fd then throw err
      if fd.params.head?.any (·.conv == .mutable) then
        throw (.immutablePlace (.var (methodCallee s "__invert__")))
      pure fd.result
  | _ => throw (.missingMethod t "__invert__")

end MojoGrimoire.Check
