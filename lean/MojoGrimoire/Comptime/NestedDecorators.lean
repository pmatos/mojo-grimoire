import MojoGrimoire.Check.Decorators
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Parse.VariableUses

/-!
The decorators of a function inside another (#1819).

They are those of a function at file scope, and are checked as such: the ones that
the language knows with the signature, and the others after the body. Only the
names in them are looked up where the function stands
(`tests/sweep/small-forms/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- Whether the language knows the decorator `d` on a function. -/
def isKnown (d : Decorator) : Bool :=
  (Check.knownDecorators .function).contains d.name || d == unfitBody

/-- Whether `x` names something where a function inside the one around `sc` stands. -/
def namesHere (sc : Scope) (x : Name) : M Bool := do
  pure ((sc.names.lookup x).isSome || Check.declaresName (← get).source x)

/-- The decorator `d` of the function `f` inside the one around `sc`, where a
declaration in scope there that `@deprecated(use=g)` names needs no other. -/
def placedDecorator (sc : Scope) (f : Name) (d : Decorator) : M Decorator := do
  let args ← d.args.mapM (·.mapM fun
    | .keyName "use" g => do pure (if g != f && (← namesHere sc g) then .keyText "reason" g else .keyName "use" g)
    | a => pure a)
  pure { d with args }

/-- The error of the decorator `d` on the function with the head `h` inside the one
around `sc`, for what only its place tells. `@export` stands on no function with parameters in brackets,
and the value of an argument needs no variable. The function itself is not declared yet, a variable has no
value at compile time, and nothing else that has the name of an unknown decorator is one. -/
def misplaced? (sc : Scope) (h : NestedHead) (d : Decorator) : M (Option Check.CheckError) := do
  let isVar (x : Name) := (sc.names.lookup x).any (·.isVariable)
  if isKnown d then
    if d.name == "export" && !h.brackets.isEmpty then return some (.invalidDecorator d.name)
    return ((d.args.getD []).findSome? fun
      | .value e => sc.names.findSome? fun (x, m) => if m.isVariable && MojoGrimoire.Parse.Expr.names x e then some x else none
      | _ => none).map dynamicError
  if d.name == h.name then return some (.notCaptured d.name)
  if isVar d.name then return some (dynamicError d.name)
  pure (some (if ← namesHere sc d.name then .invalidDecorator d.name else .unknownVariable d.name))

/-- The head `h` of a function inside the one around `sc` with the decorators that
are right as far as their place tells, and the statement that stands after the function for the
error of the last of the others, if it has any. -/
def placedHead (sc : Scope) (h : NestedHead) : M (NestedHead × List Stmt) := do
  if h.decorators.isEmpty then return (h, [])
  let ds ← h.decorators.mapM fun d => do pure (d, ← misplaced? sc h d)
  let decorators ← (ds.filter (·.2.isNone)).mapM (placedDecorator sc h.name ·.1)
  let fault ← match (ds.filterMap (·.2)).getLast? with
    | none => pure []
    | some e => do pure [.expr (.call (← marked e) [])]
  pure ({ h with decorators }, fault)

/-- The decorators of the method `m` of the closure `c`, as those of the function
`name` that is checked where the closure stands. -/
def bodyDecorators (prog : Program) (c m name : Name) : List (Name × List Decorator) :=
  ((prog.decorators.lookup (c ++ "." ++ m)).map (name, ·)).toList

end MojoGrimoire.Comptime
