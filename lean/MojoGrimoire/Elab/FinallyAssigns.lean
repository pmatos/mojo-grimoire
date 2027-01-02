import MojoGrimoire.Check.State
import MojoGrimoire.Core.Closure

/-!
A `finally` that assigns to a field of a `deinit` parameter (#1592).

A method that takes `deinit self` destroys the fields one by one, each after its own
last use (`MojoGrimoire.Elab.dyingParams`). That ends where a `return` stands inside a
`try` whose `finally` assigns to a field, or to all of `self`: the value must be whole again
after the cleanup, so it lives and dies there as a `var` parameter does.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether the statement `s` holds a `return`. -/
def Stmt.holdsReturn : Stmt → Bool
  | .ret _ => true
  | .ifElse _ yes no => blockHoldsReturn yes || blockHoldsReturn no
  | .whileLoop _ body => blockHoldsReturn body
  | _ => false

/-- Whether the block `b` holds a `return`. -/
def blockHoldsReturn : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.holdsReturn s || blockHoldsReturn rest
end

mutual
/-- Whether the statement `s` assigns to the variable `x` or to a part of it. -/
def Stmt.fills (x : Name) : Stmt → Bool
  | .assign p _ => (splitPlace p).1 == x
  | .ifElse _ yes no => blockFills x yes || blockFills x no
  | .whileLoop _ body => blockFills x body
  | _ => false

/-- Whether the block `b` assigns to the variable `x` or to a part of it. -/
def blockFills (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.fills x s || blockFills x rest
end

mutual
/-- Whether the statement `s` holds a `try` with a `return` in it whose `finally` assigns to `x`. -/
def Stmt.refills (x : Name) : Stmt → Bool
  | .ifElse c yes no =>
    c == .call "$finally" [] && blockHoldsReturn yes && blockFills x no || blockRefills x yes || blockRefills x no
  | .whileLoop _ body => blockRefills x body
  | _ => false

/-- Whether the block `b` holds a `try` with a `return` in it whose `finally` assigns to `x`. -/
def blockRefills (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.refills x s || blockRefills x rest
end

/-- The parameter `prm` of a method with the body `body` as its value dies there: a `deinit` one that a
`finally` fills after a `return` dies as a `var` one. A closure that is called keeps what its body puts in it,
as a `mut` one does (#2504). -/
def settledParam (body : List Stmt) (prm : Param) : Param :=
  if prm.isCalledClosure then { prm with conv := .mutable } else
  if prm.conv == .deinit && blockRefills prm.name body then { prm with conv := .owned } else prm

end MojoGrimoire.Elab
