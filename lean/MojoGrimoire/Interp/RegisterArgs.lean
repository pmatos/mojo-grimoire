import MojoGrimoire.Check.PointerCalls
import MojoGrimoire.Interp.Operand

/-!
Arguments that a `read` parameter gets in registers (#1903, rule 4 of `tests/sweep/layout/README.md`).

A `read` parameter is the caller's place, but a value of a register type is passed as its bits: a number, a
pointer, a view, an owner of memory, a struct that says so, and an optional value or a tuple of such values.
The callee then has a value at an address of its own. What it holds elsewhere is shared, not copied, and it is
not destroyed with the parameter. A store to the caller's variable through an address does not change it.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The arguments `args` of a call of `fd` as its parameters `prms` take them: a place that a `read` parameter
gets in registers (`movesInRegisters`) is read when the call is made. A result that names a place of the
caller, or that holds a pointer, may lead to the argument, which then stays where it is. -/
def registerArgs (prog : Program) (fd : FunDecl) (args : List Arg) : EvalM (List Arg) :=
  if fd.origin.isSome || holdsPointer fd.result then pure args else go fd.params args
where
  /-- The arguments `args` for the parameters `prms`. -/
  go : List Param → List Arg → EvalM (List Arg)
    | prm :: prms, a :: args => do
      if prm.conv == .out && prm.name != "self" then return ← go prms (a :: args)
      let a ← match a with
        | .place r => if prm.conv == .read && (prm.ty == staticText || movesInRegisters prog prm.ty)
          then do pure (.value (← readRef r)) else pure a
        | a => pure a
      return a :: (← go prms args)
    | _, args => pure args

end MojoGrimoire.Interp
