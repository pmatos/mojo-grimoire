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
  | .int => m != "__call__"
  | .string => (StringOp.ofMethod m).isSome
  | .bool => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__", "__bool__"].contains m
  | .list _ => ["__add__", "__mul__", "__eq__", "__ne__", "__bool__"].contains m
  | .array .. => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__"].contains m
  | .struct s => (findStruct prog s).any fun sd => (findMethod sd m).isSome
  | .noneType | .unknown | .listIter .. => false
  | .fn .. => m == "__call__"
  | .str _ => literalHasMember m

/-- The method that the binary operator `op` calls: on its left operand,
or `__bool__` on each operand of `and` and `or`. -/
def binaryMethod : BinOp → Name
  | .add => "__add__"
  | .sub => "__sub__"
  | .mul => "__mul__"
  | .floorDiv => "__floordiv__"
  | .mod => "__mod__"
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
  | .not | .truth => "__bool__"
  | .invert => "__invert__"

/-- Whether a value of the type `t` is tested by the `__bool__` that the
model gives it, beside a `Bool`: an `Int`, a `String` or a list (#187). -/
def builtinTested (t : Ty) : Bool :=
  t == .int || t == .string || t matches .str _ | .list _

/-- The type `t`, with a literal taken as the `String` that it becomes
where a value is stored or chosen, as by `and` and `or` (#238). -/
def textual : Ty → Ty
  | .str _ => .string
  | t => t

/-- Whether `and` and `or` on two operands of the type `t` give the
operand that decides, of that type, as the compiler's do: a struct,
which its `__bool__` tests (#191), an `Int`, a `String` or a list (#187). On operands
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
operand of the type `t`: a `Bool`, an `Int`, a `String` or a list, whose `__bool__`
the model gives (#187). A struct's `__bool__` is a call that inference
makes. -/
def testable (t : Ty) : Bool :=
  t == .bool || builtinTested t

/-- The type of the result of the operator `op` on operands of types `a` and
`b`. `and` and `or` on two operands of the same type give it when they
give the operand that decides (`testedSame`). -/
def binaryTy (op : BinOp) (a b : Ty) : Except CheckError Ty :=
  match op with
  | .add | .sub | .mul | .floorDiv | .mod => do
    unless a == .int do throw (.typeMismatch .int a)
    unless b == .int do throw (.typeMismatch .int b)
    pure .int
  | .lt | .le | .gt | .ge | .eq | .ne => do
    unless a == .int || a == .bool do throw (.typeMismatch .int a)
    unless b == a do throw (.typeMismatch a b)
    pure .bool
  | .and | .or => do
    if let some t := decidingTy (some a) (some b) then return t
    unless a == .bool do throw (.typeMismatch .bool a)
    unless b == .bool do throw (.typeMismatch .bool b)
    pure .bool

/-- Whether the operator `op` compares: `<`, `<=`, `>`, `>=`, `==` or
`!=`. -/
def compares (op : BinOp) : Bool :=
  op matches .lt | .le | .gt | .ge | .eq | .ne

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

/-- The type of the result of the binary operator `op`, whatever its
operands: an `Int` for arithmetic, and a `Bool` for any other. -/
def binaryResult : BinOp → Ty
  | .add | .sub | .mul | .floorDiv | .mod => .int
  | _ => .bool

/-- The type of the result of the operator `op` on an operand of type `a`. -/
def unaryTy (op : UnOp) (a : Ty) : Except CheckError Ty :=
  match op with
  | .neg => if a == .int then pure .int else throw (.typeMismatch .int a)
  | .not | .truth => if testable a then pure .bool else throw (.typeMismatch .bool a)
  | .invert =>
    if a == .int then pure .int
    else if a == .bool then pure .bool
    else throw (.typeMismatch .int a)

/-- The value of an index made only of integer literals, negation, inversion, `+`, `-`,
`*`, `//` and `%`: Mojo computes it when it compiles the program, with
`BinOp.arith`, as the interpreter does at run time. -/
def constInt : Expr → Option Int
  | .int k => some k
  | .unary .neg a => (constInt a).map (- ·)
  | .unary .invert a => (constInt a).map (fun x => -(x + 1))
  | .binary op a b => do
    let f ← op.arith
    pure (f (← constInt a) (← constInt b))
  | _ => none

/-- The number of operands, `self` among them, that the operator method
`m` takes, for the operator methods that inference calls (#191): two for
a binary, reflected or in-place operator, one for `__neg__`, `__bool__`
and `__invert__`. -/
def inferredOperatorArity (m : Name) : Option Nat :=
  if m == "__neg__" || m == "__bool__" || m == "__invert__" then some 1
  else if ["__add__", "__sub__", "__mul__", "__floordiv__", "__mod__", "__lt__", "__le__",
      "__gt__", "__ge__", "__eq__", "__ne__", "__radd__", "__rsub__", "__rmul__",
      "__rfloordiv__", "__rmod__", "__iadd__", "__isub__", "__imul__"].contains m then some 2
  else none

/-- The in-place operator methods, including those whose operator syntax
is outside the subset (#200). -/
def inPlaceOperator (m : Name) : Bool :=
  ["__iadd__", "__isub__", "__imul__", "__itruediv__", "__ifloordiv__", "__imod__",
    "__ipow__", "__imatmul__", "__ilshift__", "__irshift__", "__iand__", "__ixor__",
    "__ior__"].contains m

/-- The least and most operands a declaration of `m` may take (#215).
The optional third operand of a power is not allowed on the reflected
method. A name such as `__getitem__` imposes no such bounds. -/
def operatorArity (m : Name) : Option (Nat × Nat) :=
  if m == "__pow__" || m == "__ipow__" then some (2, 3)
  else if ["__pos__", "__await__", "__mlir_i1__"].contains m then some (1, 1)
  else if inPlaceOperator m ||
      ["__truediv__", "__matmul__", "__lshift__", "__rshift__", "__and__", "__or__",
       "__xor__", "__rtruediv__", "__rmatmul__", "__rlshift__", "__rrshift__", "__rand__",
       "__ror__", "__rxor__", "__rpow__", "__contains__", "__is__", "__isnot__"].contains m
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
struct's `__bool__` test applies to what the test gives (#420): an `Int`
and a `Bool` do, and a struct when it declares it. -/
def invertible (prog : Program) (t : Ty) : Bool :=
  match t with
  | .int | .bool => true
  | .struct s => ((findStruct prog s).bind (findMethod · "__invert__")).isSome
  | _ => false

/-- The type of the `__invert__` of a value of the type `t`, which `not` on
a struct's `__bool__` test applies to what the test gives (#420): `~` of
an `Int` gives an `Int`, the negation of a `Bool` a `Bool`, and a
struct's `__invert__` its result. A type without one is `missingMethod`,
a wrong operand count is `arityMismatch`, and a method whose
`self` is `mut` needs a place that may change, and what a `__bool__`
gives is a temporary (`immutablePlace`), as the compiler reports it. -/
def invertTy (prog : Program) (t : Ty) : Except CheckError Ty :=
  match t with
  | .bool => pure .bool
  | .int => pure .int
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
