import MojoGrimoire.Check.Expr

/-!
What an assignment may not change (#431). A name that no variable in scope
hides, and that names a struct or a function of the program, or a name of
the standard library's prelude (`builtinName`) that the program does not
hide with a struct or a function of its own, is a declaration rather than a
place: an assignment to it is `immutablePlace` before its value, as the
compiler reports "expression must be mutable in assignment". So is an
assignment to a subscript of a prelude name, once each index expression's
own error is reported and before the index's misfit or the value: the
compiler types a place from its variable outward, and checks an index once
the place it indexes is typed.

A subscript whose root is a struct of the program, a field of a
declaration, and a transfer are left to the checks that report their own
error, whose messages the compiler gives without a class here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name a place starts from, if every step from it is a subscript;
`none` through a field or a transfer. -/
def indexRoot : Place → Option Name
  | .var x => some x
  | .index q _ => indexRoot q
  | _ => none
termination_by p => sizeOf p

/-- Checks the index expressions of a place rooted in a declaration, from
the innermost out, without their misfit or a later pass's errors. -/
def checkIndexExprs (prog : Program) : Place → CheckM Unit
  | .var _ => pure ()
  | .index q i => do checkIndexExprs prog q; let _ ← checkExprAs prog false i
  | _ => pure ()
termination_by p => sizeOf p

/-- Whether the name `x`, with no variable in scope, names a declaration
that an assignment may not change: a struct or a function of the program,
or a name of the standard library's prelude that the program does not hide
with a struct or a function of its own. -/
def declarationTarget (prog : Program) (x : Name) : Bool :=
  (findStruct prog x).isSome || (findFun prog x).isSome || builtinName prog x

/-- Rejects the place `p`, assigned to, when it is a subscript of a prelude
name whose root no variable in scope hides: after each index expression's
own error, `immutablePlace`. -/
def rejectSubscriptTarget (prog : Program) (p : Place) : CheckM Unit := do
  match p with
  | .index _ _ => do
    match indexRoot p with
    | some x => do
      if (← findVar x).isNone && builtinName prog x then
        checkIndexExprs prog p
        throw (CheckError.immutablePlace p)
    | none => pure ()
  | _ => pure ()

end MojoGrimoire.Check
