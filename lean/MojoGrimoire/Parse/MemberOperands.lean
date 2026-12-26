import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Check.Overloads

/-!
A member `.c` with no type before it, or a literal in braces, beside an operator, and such a
member among the arguments of a call (#1810, #1770).

An operator calls a method, and `.c` is an argument of that call. In `q + .c`
it is one of `q.__add__`, so `.c` has the type of the parameter. In `.c + q` it
has the type that the parameter of `q.__radd__` has, and no type if `q` has no
such method or several. Braces, as in `q + {1}`, are read in the same way. A call of an
overloaded function chooses without it: `.c` fits each parameter (`tests/sweep/member-types/README.md`).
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

/-- Whether `e` is a literal in braces that holds a value. -/
def holdsValues (e : Expr) : Bool := e matches .call "$setOf" (_ :: _)

/-- The type that the operand `e` of `op` is expected to have, beside another of
the type `t`; `reflected` says that `e` is the left one. It is known only for
one that takes its type from where it stands (`takesExpected`), a literal in braces too. No string is added on the
right of `.c`, but one is on the right of `{x}`, and `.c` before an array, or added to a list, has no type. Braces with
names on the left have the type of a parameter only. Of the types of the library
only numbers, truth values and vectors have the methods that a left operand is an argument of:
`{1} - s` for a set `s` is a difference of sets. -/
def besideMember (prog : Program) (op : BinOp) (reflected : Bool) (t : Thunk (Option Ty)) (e : Expr) : Ty :=
  if !takesExpected e || op == .and || op == .or then .unknown else
  match memberMethods prog op reflected t.get with
  | some (_, _, [c]) => ((otherParam c).map (·.ty)).getD .unknown
  | some _ => .unknown
  | none =>
    let number := t.get.any fun t => t.isNum || t == .bool || t.lanes?.isSome
    if textTy t.get then if op == .mul && !reflected then .int else
      if reflected && !compares op && !(op == .add && holdsValues e) then .unknown else .string
    else if reflected && (if inBraces e then !compares op && !number else
      !startsExpected e || t.get.any fun t => t matches .array .. || !compares op && t matches .list _) then .unknown
    else t.get.getD .unknown

/-- The operand `e` of `op`, which `infer` gives where a type is expected, beside another of
the type `t`; `reflected` says that `e` is the left one. A literal in braces that does not
fit the type expected of it (`besideMember`) has its own type, which the operator does not take. -/
def operandBeside (prog : Program) (op : BinOp) (reflected : Bool) (t : Thunk (Option Ty)) (e : Expr)
    (infer : Ty → Expr × Option Ty) : Expr × Option Ty :=
  let r := infer (besideMember prog op reflected t e)
  if inBraces e && r.2.isNone then infer .unknown else r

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
