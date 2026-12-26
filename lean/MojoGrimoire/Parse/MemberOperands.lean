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

/-- The declarations of the method `m` of the type `t`. -/
def declaredMethods (prog : Program) (t : Ty) (m : Name) : List FunDecl :=
  let several := (methodCandidates prog t m).map (·.fd)
  if several.length ≥ 2 then several else ((declaredMethod prog (some t) m).map (·.2)).toList

/-- What the struct `t` of the program declares for the operator `op`, whose
other operand is a member, on the right of the operator or `reflected`, on its left:
the name of the struct, that of the method, and its declarations. -/
def memberMethods (prog : Program) (op : BinOp) (reflected : Bool) (t : Option Ty) :
    Option (Name × Name × List FunDecl) := do
  let some (.struct s) := t | none
  let sd ← findStruct prog s
  guard (!isAppliedName s && !sd.trait && !sd.archetype)
  let m := if reflected then reflectedMethod op else binaryMethod op
  let cs := declaredMethods prog (.struct s) m
  -- The library supplies the comparison of the cases of an `enum`.
  guard (!cs.isEmpty || !((op == .eq || op == .ne) && conformsTo prog (.struct s) "Equatable"))
  pure (s, m, cs)

/-- The type that the operand `e` of `op` is expected to have, beside another of
the type `t`; `reflected` says that `e` is the left one. It is known only for
one that takes its type from where it stands (`lacksType`). No string is added on the
right of `.c`, and `.c` before an array, or added to a list, has no type. Braces with
names on the left have the type of a parameter only. -/
def besideMember (prog : Program) (op : BinOp) (reflected : Bool) (t : Thunk (Option Ty)) (e : Expr) : Ty :=
  if !lacksType e || op == .and || op == .or then .unknown else
  match memberMethods prog op reflected t.get with
  | some (_, _, [c]) => ((otherParam c).map (·.ty)).getD .unknown
  | some _ => .unknown
  | none =>
    if textTy t.get then if op == .mul && !reflected then .int else if reflected && !compares op then .unknown else .string
    else if reflected && (!startsExpected e || t.get.any fun t => t matches .array .. || !compares op && t matches .list _) then .unknown
    else t.get.getD .unknown

/-- The type that the left operand `a` of `op` is expected to have, before a right one
of the type `t`, or `leaf` as far as it shows without inference: that of a member
(`besideMember`), and that of braces (`besideBraces`) beside a vector, or in a comparison,
which the right side may answer. -/
def leftOperandTy (prog : Program) (op : BinOp) (t : Thunk (Option Ty)) (leaf : Option Ty) (a : Expr) : Ty :=
  if !inBraces a then besideMember prog op true t a
  else if (t.get.bind Ty.lanes?).isSome then besideBraces t.get a
  else if [.eq, .ne, .lt, .le, .gt, .ge].contains op then besideBraces leaf a else .unknown

/-- The operation `op` on `a` and `b`, inferred as `left` and `right`, one of them
a member with no type of its own, beside a value of a struct of the program: the
call of the method of that value, or of the name of the error. Braces with names have
chosen among several methods already. -/
def memberOperation (prog : Program) (op : BinOp) (a b : Expr) (left right : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  guard (op != .and && op != .or)
  if isUntypedMember b then
    let (s, m, cs) ← memberMethods prog op false left.2
    guard (cs.length < 2 || startsExpected b || right.2.isNone)
    match cs with
    | [c] => pure (operatorCall prog s m [left.1, right.1], some c.result)
    -- Which method is meant is asked before what the member is.
    | [] => pure (.binary op left.1 left.1, none)
    | _ => pure (operatorCall prog s (ambiguousName m) [left.1, .int 0], none)
  else
    guard (isUntypedMember a)
    let (s, m, cs) ← memberMethods prog op true right.2
    -- The left operand has no type, which is its error.
    let [c] := cs | pure (.binary op left.1 right.1, none)
    pure (operatorCall prog s m [left.1, right.1] (reflected := true), some c.result)

/-- The types that the arguments `args` of the function `f` of the library are
expected to have, where all its parameters have one type: one that `lacksType`
has that of the others, whose types are `known`. -/
def sameTypeMembers (prog : Program) (f : Name) (args : List Expr) (known : Thunk (List (Expr × Option Ty))) : List Ty :=
  if !["min", "max"].contains f || !args.any lacksType || prog.funs.any (·.name == f) then [] else
  let t := (known.get.findSome? (·.2)).getD .unknown
  args.map fun a => if lacksType a then t else .unknown

end MojoGrimoire.Parse
