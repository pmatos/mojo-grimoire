import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Check.Binary

/-!
Scalar operands of a subscript on a hidden collection name.

The same arithmetic can supply an index in a type or in a value
expression. In a type, a dynamic intermediate result matters as soon
as the operation producing it succeeds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The innermost variable named `x`, including a declaration that
`unshadow` renamed in a nested block. -/
def TyEnv.sourceVar (env : TyEnv) (x : Name) : Option (Name × Ty) :=
  env.vars.find? fun v => bindsSourceName x v.1

/-- The value of a scalar expression, or a type supplied as a value.
The latter cannot serve as an instance of the type it names. -/
inductive IndexOperand where
  | value (ty : Ty) (constant : Bool)
  | typeValue (ty : Ty)

/-- In an annotation the first successful operation that depends on a
variable is already a dynamic value. In an expression its result is
available to the enclosing operation. -/
def IndexOperand.computed (annotation : Option Name) (ty : Ty) (constant : Bool) :
    Except CheckError IndexOperand := do
  if let some x := annotation then
    unless constant do throw (.valueAsType x)
  pure (.value ty constant)

/-- A type used as an operator's receiver can lack the method
altogether or fail to supply its instance parameter. The String type
declares methods that the model does not run, such as `__mul__`. -/
def IndexOperand.receiverTy (prog : Program) (m : Name) :
    IndexOperand → Except CheckError (Ty × Bool)
  | .value t c => pure (t, c)
  | .typeValue t =>
    if hasMethod prog t m || t == .string && stringHasMember m then
      throw (.typeMismatch t .unknown)
    else throw (.missingMethod .unknown m)

/-- The place of a scalar index operand in the current scope.
An operation or a literal supplies no writable location. -/
def TyEnv.indexArgument (env : TyEnv) : Expr → Expr
  | .place (.var x) => .place (.var (((env.sourceVar x).map Prod.fst).getD x))
  | e => e

/-- Fit the arguments of a resolved operator or getter before using
its result. An argument supplied by a nested subscript has a type
but no scalar operand expression. A stored function value cannot
use the wider conversions available to a function name. -/
def TyEnv.indexMethod (prog : Program) (env : TyEnv) (callee : Name) (fd : FunDecl)
    (receiver : Expr) (args : List (Option Expr × Ty)) : Except CheckError Ty := do
  let sig := funSig fd true
  if let some err := arityMisfit .call fd.name sig.params.length args.length then throw err
  let pass (arg : Option Expr) (prm : Param) : Except CheckError Unit := do
    if prm.conv == .mutable then
      let some (.place p) := arg | throw (temporaryPassedMut callee)
      unless env.canPass prog (.place p) prm do throw (.immutablePlace p)
  if let some p := sig.self then pass (some receiver) p
  for (arg, t) in args, p in sig.params do
    pass arg p
    let bound := (p.conv == .ref || p.conv == .mutable) && arg.any (· matches .place _)
    unless t == p.ty || fnConverts t p.ty || (bound && sameShape t p.ty true) do
      throw (.typeMismatch p.ty t)
  pure sig.result

/-- Resolve a binary operator on scalar index operands. Both operand
types are known here. As in a value expression, consider the forward
and reflected declarations before the built-in operator. Arithmetic
operators have no trait defaults to choose between. -/
def TyEnv.indexBinary (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr) (ta tb : Ty) :
    Except CheckError Ty := do
  let fits (t : Ty) (p : Param) := t == p.ty || nameConverts t p.ty
  let a := env.indexArgument a
  let b := env.indexArgument b
  if let some (s, fd, reflected) := chooseBinary prog env.resolved op (some ta) (some tb)
      (fits ta) (fits tb) (env.canPass prog a) (env.canPass prog b) (fun _ fd _ => fd) then
    methodResolution prog env.resolved s fd
    let (receiver, other) := if reflected then (b, (some a, ta)) else (a, (some b, tb))
    return ← env.indexMethod prog (methodCallee s fd.name reflected) fd receiver [other]
  match methodBinaryTy prog op ta tb with
  | .ok t => pure t
  | .error err =>
    if let some (fit, _) := rightParam op a b ta then throw (fit.misfit err)
    throw err

/-- Resolve a scalar operand in a type position. Names denote their
current bindings, including shadowing declarations. Arithmetic uses the
ordinary operator rules, without reading or moving a value. -/
def TyEnv.indexOperand (prog : Program) (env : TyEnv) (owner annotation : Option Name) :
    Expr → Except CheckError IndexOperand
  | .int _ => pure (.value .int true)
  | .bool _ => pure (.value .bool true)
  | .place (.var x) => do
    if x == "Self" then
      if let some s := owner then return .typeValue (.struct s)
    if let some (_, t) := env.sourceVar x then return .value t false
    let t := Ty.bindBuiltin prog (namedType x)
    if let some err := typeNameError prog t then throw err
    pure (.typeValue t)
  | .unary op a => do
    let arg ← env.indexOperand prog owner annotation a
    let (t, constant) ← arg.receiverTy prog (unaryMethod op)
    let result ← match declaredMethod prog (some t) (unaryMethod op) with
      | some (s, fd) => do
        methodResolution prog env.resolved s fd
        env.indexMethod prog (methodCallee s fd.name) fd (env.indexArgument a) []
      | none => methodUnaryTy prog op a t
    IndexOperand.computed annotation result constant
  | .binary op a b => do
    let left ← env.indexOperand prog owner annotation a
    let right ← env.indexOperand prog owner annotation b
    let (ta, ca) ← left.receiverTy prog (binaryMethod op)
    let .value tb cb := right | throw (.noMatchingMethod (binaryMethod op))
    IndexOperand.computed annotation (← env.indexBinary prog op a b ta tb) (ca && cb)
  | _ => throw (.invalidType .unknown)

end MojoGrimoire.Parse
