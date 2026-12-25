import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Check.Overloads

/-!
A member `.c` with no type before it, beside an operator and among the
arguments of a call (#1810).

An operator calls a method, and `.c` is an argument of that call. In `q + .c`
it is one of `q.__add__`, so `.c` has the type of the parameter. In `.c + q` it
has the type that the parameter of `q.__radd__` has, and no type if `q` has no
such method or several. A call of an overloaded function chooses without it:
`.c` fits each parameter (`tests/sweep/member-types/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether inference made `e` from a member of which no type was expected. -/
def isUntypedFault : Expr → Bool
  | .call f [] => f == CaseFault.untyped.callee
  | _ => false

/-- What the struct `t` of the program declares for the operator `op`, whose
other operand is a member, on the right of the operator or `reflected`, on its left:
the name of the struct, that of the method, and its declarations. -/
def memberMethods (prog : Program) (op : BinOp) (reflected : Bool) (t : Option Ty) :
    Option (Name × Name × List FunDecl) := do
  let some (.struct s) := t | none
  let sd ← findStruct prog s
  guard (!isAppliedName s && !sd.trait && !sd.archetype)
  let m := if reflected then reflectedMethod op else binaryMethod op
  let several := (methodCandidates prog (.struct s) m).map (·.fd)
  let cs := if several.length ≥ 2 then several else ((declaredMethod prog t m).map (·.2)).toList
  -- The library supplies the comparison of the cases of an `enum`.
  guard (!cs.isEmpty || !((op == .eq || op == .ne) && conformsTo prog (.struct s) "Equatable"))
  pure (s, m, cs)

/-- The type that the operand `e` of `op` is expected to have, beside another of
the type `t`; `reflected` says that `e` is the left one. It is known only for
a member with no type of its own, and for values in braces beside a vector. -/
def besideMember (prog : Program) (op : BinOp) (reflected : Bool) (t : Thunk (Option Ty)) (e : Expr) : Ty :=
  if (match e with | .call f _ => f == setCall | _ => false) && (t.get.bind Ty.lanes?).isSome then t.get.getD .unknown else
  if !isUntypedMember e || op == .and || op == .or then .unknown else
  match memberMethods prog op reflected t.get with
  | some (_, _, [c]) => ((otherParam c).map (·.ty)).getD .unknown
  | some _ => .unknown
  | none => if op == .mul && !reflected && textTy t.get then .int else t.get.getD .unknown

/-- The type that the left operand `a` of `op` is expected to have, before a right one
of the type `t`, or `leaf` as far as it shows without inference: that of a member
(`besideMember`), and in a comparison that of braces (`besideBraces`), which the right side
may answer. -/
def leftOperandTy (prog : Program) (op : BinOp) (t : Thunk (Option Ty)) (leaf : Option Ty) (a : Expr) : Ty :=
  if !inBraces a then besideMember prog op true t a
  else if [.eq, .ne, .lt, .le, .gt, .ge].contains op then besideBraces leaf a else .unknown

/-- The right operand `b` of `op`, which `infer` gives where a type is expected,
beside a left one of the type `t`. A literal in braces that does not
fit `t` has its own type, which the operator does not take. -/
def rightOperand (prog : Program) (op : BinOp) (t : Option Ty) (b : Expr) (infer : Ty → Expr × Option Ty) :
    Expr × Option Ty :=
  if !inBraces b then infer (besideMember prog op false t b) else
  let r := infer (besideBraces t b)
  if r.2.isNone then infer .unknown else r

/-- The operation `op` on `a` and `b`, inferred as `left` and `right`, one of them
a member with no type of its own, beside a value of a struct of the program: the
call of the method of that value, or of the name of the error. -/
def memberOperation (prog : Program) (op : BinOp) (a b : Expr) (left right : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  guard (op != .and && op != .or)
  if isUntypedMember b then
    let (s, m, cs) ← memberMethods prog op false left.2
    match cs with
    | [c] => pure (operatorCall prog s m [left.1, right.1], some c.result)
    -- Which method is meant is asked before what the member is.
    | [] => pure (.binary op left.1 left.1, none)
    | _ => pure (operatorCall prog s (ambiguousName m) [left.1, .int 0], none)
  else
    guard (isUntypedMember a)
    let (s, m, cs) ← memberMethods prog op true right.2
    let [c] := cs | pure left
    pure (operatorCall prog s m [left.1, right.1] (reflected := true), some c.result)

/-- The types that the arguments `args` of the function `f` of the library are
expected to have, where all its parameters have one type: a member with no type
of its own has that of the others, whose types are `known`. -/
def sameTypeMembers (prog : Program) (f : Name) (args : List Expr) (known : Thunk (List (Expr × Option Ty))) : List Ty :=
  if !["min", "max"].contains f || !args.any isUntypedMember || prog.funs.any (·.name == f) then [] else
  let t := (known.get.findSome? (·.2)).getD .unknown
  args.map fun a => if isUntypedMember a then t else .unknown

end MojoGrimoire.Parse
