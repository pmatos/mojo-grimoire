import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.GenericValues
import MojoGrimoire.Check.NamedValues
import MojoGrimoire.Check.FunValue
import MojoGrimoire.Core.Chain
import MojoGrimoire.Core.RangeType

/-!
The name of several functions where an operand, an index or an element of a
tuple stands (#1597).

Such a name is a value only where a function type chooses one of the functions.
Elsewhere it is an error, whose class tells what takes the value: a parameter
of one known type does not fit it, and a parameter that takes its type from the
value, as that of an operator of a literal, cannot tell which function is meant.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The marked name of several functions that the value `e` is, when nothing has
chosen one of them (`ambiguousName`). A method of a value has errors of its own
(`methodReference`). -/
def unsettledName? : Expr → Option Name
  | .funRef f => if isAmbiguousName f && (referencedMethod? f).isNone then some f else none
  | _ => none

/-- Whether a method of the struct `s` named `m` takes a function. -/
def takesFunction (prog : Program) (s m : Name) : Bool :=
  (findStruct prog s).any (·.methods.any fun fd => baseName fd.name == m && fd.params.any (·.ty matches .fn ..))

/-- The operand `right` of the operation `op` on a value of the type `left`, where the
name of several functions is the one that the method of the operator takes. -/
def settledRight (prog : Program) (op : BinOp) (left : Option Ty) (right : Expr × Option Ty) : Expr × Option Ty :=
  let found : Option (Expr × Option Ty) := do
    let f ← unsettledName? right.1
    let some (.struct s) := left | none
    let sd ← findStruct prog s
    let fd ← prog.funs.find? fun (fd : FunDecl) => baseName fd.name == markedBaseName f && sd.methods.any fun m =>
      baseName m.name == binaryMethod op && m.params.any (nameConverts (funTy prog fd) ·.ty)
    pure (.funRef fd.name, some (funTy prog fd))
  found.getD right

/-- What stands for the operation `op` on the value `left` and the name of
several functions, `right`: a call that is the error of the operation. One that a
struct has once, or a variable of a number type, takes a value of a known type;
one that a struct has several times fits none of its forms; one that an array
lacks is missing whatever the operand; `and`, `or`, `**`, a
text and a number literal leave the name with no meaning. -/
def unsettledRight? (prog : Program) (op : BinOp) (left right : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let f ← unsettledName? right.1
  if op == .mul && textTy left.2 then return (.call chainMisfit [], none)
  if op == .and || op == .or || op == .pow || textTy left.2 || (literalNumber? left.1).isSome then
    return (.call f [], none)
  let m := binaryMethod op
  match left.2 with
  | some (.array ..) => return (.binary op left.1 (.int 0), none)
  | some (.num _) => return (.call chainMisfit [], none)
  | some (.struct s) =>
    guard !(takesFunction prog s m)
    let sd ← findStruct prog s
    match sd.methods.countP (baseName ·.name == m) with
    | 0 => none
    | 1 => return (.call chainMisfit [], none)
    | _ => return (.call (methodCallee s ("$operator" ++ noMatchName m)) [], none)
  | _ => none

/-- What the augmented assignment by `op` to a place of the type `t` reads for
its value `e`, which `infer` infers. The name of several functions there fits no
number and no `Bool`, and leaves a text with no meaning. A method named without a
call (`methodReference`) fits no type, and none of several methods of the operator.
Where the type lacks the method of the operator, that is the error, which any value
shows. -/
def updateValue (prog : Program) (op : BinOp) (t : Option Ty) (e : Expr) (infer : Unit → Expr × Option Ty) : Expr :=
  let several := if e matches .place (.var _) then unsettledName? (infer ()).1 else none
  let method := if e matches .place (.field ..) then
      match (infer ()).1 with
      | .funRef f => if (referencedMethod? f).isSome then some f else none
      | _ => none
    else none
  match several <|> method, t with
  | some f, some t =>
    if textTy (some t) then (if op != .add then .int 0 else if method.isSome then e else .call f []) else
    match t with
    | .num _ => .call chainMisfit []
    | .bool => if [.bitAnd, .bitOr, .bitXor].contains op then .call chainMisfit [] else .int 0
    | .array .. => .int 0
    | .struct s =>
      match (findStruct prog s).elim 0 (·.methods.countP fun fd => baseName fd.name == inPlaceMethod op) with
      | 0 => .int 0
      | 1 => e
      | _ => if method.isSome then .call (methodCallee s ("$operator" ++ noMatchName (inPlaceMethod op))) [] else e
    | _ => e
  | _, _ => e

/-- What stands for the subscript of a value of the type `t` whose index `i` is
the name of several functions. A list, a range and a text take indices of more
than one type, and a struct with one getter the type of that one. -/
def unsettledIndex? (prog : Program) (t : Option Ty) (i : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let f ← unsettledName? i.1
  match t with
  | some (.struct s) =>
    if (rangeType? (.struct s)).isSome then return (.call f [], none)
    guard !(takesFunction prog s "__getitem__")
    return (.call chainMisfit [], none)
  | some (.num _) => return (.call chainMisfit [], none)
  | some _ => return (.call f [], none)
  | none => none

/-- What stands for a subscript of the function `x`, with the index `i`: an
unknown name in the index is the first error, and several functions named `x`
are not told apart by it. -/
def functionSubscript? (prog : Program) (env : TyEnv) (q : Place) (i : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let .var x := q | none
  if isAmbiguousName x then return (.funRef x, none)
  guard ((env.lookup x).isNone && (findFun prog x).isSome)
  if let (.place (.var _), none) := i then return i
  guard (overloadedFun prog x)
  return (.funRef (ambiguousName x), none)

/-- What stands for the subscript `q[i]`, where `q` has the type `t`, when `q` or
`i` names functions: a generic function takes type arguments there
(`genericValue?`). Only a name alone is looked at in the index, with `infer`, so
that nested subscripts are not inferred again at each level. -/
def unsettledSubscript? (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr)
    (infer : Unit → Expr × Option Ty) : Option (Expr × Option Ty) :=
  let generic? := if let .var g := q then genericValue? prog env g (((indices? i).getD [i]).map writtenArgument) else none
  let index := if (splitKeyword i).2 matches .place (.var _) then infer () else (i, none)
  generic? <|> functionSubscript? prog env q index <|> unsettledIndex? prog t ((splitKeyword index.1).2, index.2)

/-- The statement that shows the errors of `e`, one of the arms `a` and `b` of a
conditional whose arms have no type in common. An arm that names several
functions has no error of its own when the other has a type, nor has an empty list literal beside no other; a method that is not
called has one. -/
def discardedArm (infer : Expr → Expr × Option Ty) (a b e : Expr) : Stmt :=
  if e matches .list .unknown [] && !(a matches .list .. && b matches .list ..) then .pass else
  let arms := [a, b].map infer
  if arms.any (·.2.isSome) && arms.any (unsettled ·.1) && (unsettledName? (infer e).1).isSome then .pass else .discard e

end MojoGrimoire.Parse
