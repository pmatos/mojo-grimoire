import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.Unsettled

/-!
An operand with no type of its own, on the right of an operator: a member `.c`, braces
with names `{x=1}`, or a list literal that holds one (#1595).

The type on the left has the method of the operator or lacks it, which comes first: `[1] + .MAX`
fails as `[1] + 1` does. A method with one parameter gives the operand the type of
that parameter, which braces must fit. Where the operator has several methods, as that of a
literal has, braces choose none of them. A text takes a view of any origin, and a member says none
(`tests/sweep/member-types/README.md`, `tests/sweep/named-braces/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `e` is braces with names. -/
def namesValues (e : Expr) : Bool := isUntypedMember e && !startsExpected e

/-- Whether the operand `e` takes its type from where it stands: one that `lacksType`, or a list literal
that holds one. -/
def takesOperandType : Expr → Bool
  | .list .unknown es => es.any lacksType
  | e => lacksType e

/-- What the inferred braces `e` hold, without the names. -/
def bracedValues : Expr → List Expr
  | e@(.call _ es) => if isUntypedBraces e then es else []
  | _ => []

/-- Whether an operator changes a value of the type `t` in place. -/
def changesInPlace (op : BinOp) : Ty → Bool
  | .num _ => op != .matMul
  | .bool => [.bitAnd, .bitOr, .bitXor].contains op
  | .string | .str _ => op == .add
  | .list _ => op == .add || op == .mul
  | .array .. | .noneType => false
  | _ => true

/-- Whether several methods stand for the operator `op` on the value `left`, so that its operand has
the type of none: on a literal, for the equality of a text and for the power of a number. -/
def choosesMethod (op : BinOp) (left : Expr × Option Ty) : Bool :=
  (literalNumber? left.1).isSome || (left.2.any (· matches .str _)) || left.2 == some .string && (op == .eq || op == .ne) ||
    op == .pow && left.2.any (·.isNum)

/-- What stands for the operand `b` with no type of its own, `right` once it is inferred, where the
operator `op` on the value `left` cannot take it: a name that `env` does not know, a call that is the error of the operation, or, where the type
of `left` lacks the method, a number. `inPlace` says that the operator changes `left`. -/
def untypedOperand? (env : TyEnv) (op : BinOp) (inPlace : Bool) (left : Expr × Option Ty) (b right : Expr) (has : Ty → Bool) : Option Expr := do
  guard (takesOperandType b && op != .and && op != .or)
  let t ← left.2
  guard (t != .unknown)
  let values := bracedValues right
  if let some e := values.find? fun | .place (.var x) => (env.lookup x).isNone | _ => false then return e
  if !has t then return .int 0
  let text := textTy (some t) && op != .mul
  let fault := if !inPlace && choosesMethod op left then methodCallee (typeName t) (operatorNoMatch (binaryMethod op)) else chainMisfit
  match b with
  | .list .. => guard text; return .call fault []
  | b =>
    if namesValues b then return .call fault values
    guard (text && op == .add)
    return .call (if fault == chainMisfit then (CaseFault.unbound (binaryMethod op)).callee else fault) []

/-- The operation `op` on the value `left` and the operand `b` with no type of its own, `right` once it is
inferred, where the operator does not take it (`untypedOperand?`). -/
def untypedRight? (prog : Program) (env : TyEnv) (op : BinOp) (left : Expr × Option Ty) (b : Expr) (right : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  guard (right.2.isNone || !namesValues b)
  let own := (memberMethods prog op false left.2).map (·.2.2)
  guard (own.isNone || namesValues b)
  let has := fun t => own.elim (hasMethod prog t (binaryMethod op)) (!·.isEmpty)
  let e ← untypedOperand? env op false left b right.1 has
  if left.2.any has then pure (e, none) else pure (.binary op left.1 e, none)

/-- The right operand `b` of `op`, which `infer` gives where a type is expected,
beside a left one of the type `t`. A literal in braces takes its type
as on the left (`operandBeside`). Braces with names have the type
of a parameter whose initializer takes them, and a list literal that holds a member has `t`. -/
def TyEnv.rightOperand (prog : Program) (env : TyEnv) (op : BinOp) (t : Option Ty) (b : Expr) (infer : Ty → Expr × Option Ty) :
    Expr × Option Ty :=
  if inBraces b then operandBeside prog op false t b infer
  else if namesValues b then
    let r := infer .unknown
    let methods := ((memberMethods prog op false t).map (·.2.2)).getD []
    let fits := takesValue prog (fun e => env.typedArg prog e (env.leafTy prog e)) r.1
    ((methods.filterMap otherParam).find? fits).elim r (infer ·.ty)
  else match b with
    | .list .unknown _ =>
      infer (if takesOperandType b && t.any (fun t => t.isNum || t matches .list _ | .array ..) then t.getD .unknown else .unknown)
    | _ => infer (besideMember prog op false t b)

/-- The operand `e` of an operator that calls the method `m` of a value of the type `t`: braces have no type
before one of several declarations is chosen, as an argument has none (#2507). -/
def openOperand (prog : Program) (t : Option Ty) (m : Name) (e : Expr) : Expr :=
  if inBraces e && (declaredMethod prog t (overloadName m 1)).isSome then ((openBracesIn [e]).head?).getD e else e

/-- The operation `op` on the value `left` and the braces `b`, which `infer` gives where a type is expected, when the
struct on the left has several methods for it: the call of the one that takes what they hold. -/
def TyEnv.openOperation? (prog : Program) (env : TyEnv) (op : BinOp) (left : Expr × Option Ty) (b : Expr)
    (infer : Ty → Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (b matches .call "$openBraces" _ || namesValues b)
  let some (.struct s) := left.2 | none
  let m := binaryMethod op
  env.overloadCall prog (valueCandidates prog (.struct s) m) m (Thunk.mk fun _ => [left, infer .unknown]) true
    (·.map fun p => literalArg p (infer p.ty).1) fun n es => operatorCall prog s n (left.1 :: es)

/-- What an augmented assignment by `op` to a place of the type `t` reads for its value `e`, which `infer`
infers (`updateValue`, `untypedOperand?`). -/
def TyEnv.updateOperand (prog : Program) (env : TyEnv) (op : BinOp) (t : Option Ty) (e : Expr) (infer : Unit → Expr × Option Ty) : Expr :=
  if !takesOperandType e then updateValue prog op t e infer else
  let r := Thunk.mk fun _ => (infer ()).1
  match t with
  | some (.struct s) =>
    let ps := (declaredMethods prog (.struct s) (inPlaceMethod op)).filterMap otherParam
    if !namesValues e || ps.isEmpty || ps.any (takesValue prog (fun e => env.typedArg prog e (env.leafTy prog e)) r.get) then e
    else .call chainMisfit (bracedValues r.get)
  | t => (untypedOperand? env op true (.place (.var "$left"), t) e r.get (changesInPlace op)).getD e

end MojoGrimoire.Parse
