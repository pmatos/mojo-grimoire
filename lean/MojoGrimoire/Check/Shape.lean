import MojoGrimoire.Check.State

/-!
The shapes of declarations: the conventions the parameters of a free
function, a method and an initializer may have, checked on each
declaration alone, before its body. A free function may not be named as a
method that the compiler requires, a function or a method takes one `out`
parameter at most, and a method's first parameter is its `self`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a free function named `__init__` or `__deinit__`: the compiler
requires a method, and reports one named so before it checks the body. -/
def checkFunctionName (fd : FunDecl) : Except CheckError Unit :=
  if fd.name == "__init__" || fd.name == "__deinit__" then throw (.notAMethod fd.name) else pure ()

/-- Rejects a parameter list in which a parameter has the convention
`deinit`, or more than one has `out`, which only the `self` of
`__init__`/`__deinit__` and the result of a function or a method may have.
The result is one `out` parameter; a free function's `out` named `self` is
outside the subset (`MojoGrimoire.Parse.Subset`), and a method's receiver
is checked by its own shape. -/
def checkConventions (fn : Name) (params : List Param) : Except CheckError Unit := do
  let outs := params.filter (·.conv == .out)
  if outs.length > 1 then throw (.invalidConvention fn)
  for prm in params do
    if prm.conv == .deinit then throw (.invalidConvention fn)

/-- Checks the parameters of the method `fd` of the struct `s`: the first is
`self`, of the struct's type, with the convention `read`, `mut`, `var`,
`ref` or `out`; at most one parameter is `out`, so a method whose `self`
is not `out` may take one later `out` parameter, its result, and one whose
`self` is `out` none; a `deinit self` is accepted as a `var self`
(#361); and a later `deinit` parameter is of the struct's type. The
compiler takes the `self` argument of an `out` method from the parameter
after it, so that parameter is there and of the struct's type: otherwise
the declaration is `invalidSelf` ("self argument must be present in
instance method" and "'self' argument must have type 'Self'"). A method
that declares `self` `out` returns nothing, and the compiler gives its
`self` the type `None` in the body (`outSelfState`). -/
def checkMethodShape (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  unless self.name == "self" && self.ty == .struct s do throw (.invalidSelf fd.name)
  if self.conv == .out then
    if fd.result != .noneType then throw (.invalidReturn fd.name)
    let some next := fd.params.tail.head? | throw (.invalidSelf fd.name)
    unless next.ty == .struct s do throw (.invalidSelf fd.name)
  if (fd.params.filter (·.conv == .out)).length > 1 then throw (.invalidConvention fd.name)
  for prm in fd.params.tail do
    if prm.conv == .deinit && prm.ty != .struct s then throw (.invalidConvention fd.name)

/-- Checks the shape of the initializer `fd` of the struct `s`: its first
parameter is `out self`, no other is `out` or `deinit`, and it returns
nothing. -/
def checkInitShape (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  unless self == ⟨.out, "self", .struct s⟩ do throw (.invalidSelf fd.name)
  unless fd.result == .noneType do throw (.invalidReturn fd.name)
  checkConventions fd.name fd.params.tail

end MojoGrimoire.Check
