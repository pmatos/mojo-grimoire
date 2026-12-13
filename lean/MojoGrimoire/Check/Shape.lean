import MojoGrimoire.Check.Places

/-!
The shapes of declarations: the conventions the parameters of a free
function, a method and an initializer may have, checked on each
declaration alone, before its body. A free function may not be named as a
method that the compiler requires, a function or a method takes one `out`
parameter at most, and a method's first parameter is its `self`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a free function named `__init__`, `__deinit__` or `__del__`: the
compiler requires a method, and reports one named so before it checks the
body. -/
def checkFunctionName (fd : FunDecl) : Except CheckError Unit :=
  if fd.name == "__init__" || fd.name == "__deinit__" || fd.name == "__del__" then
    throw (.notAMethod fd.name)
  else pure ()

/-- Rejects a parameter list in which more than one parameter has the
convention `out`: a function has one result. -/
def checkOuts (fn : Name) (params : List Param) : Except CheckError Unit :=
  if (params.filter (·.conv == .out)).length > 1 then throw (.invalidConvention fn) else pure ()

/-- Rejects a parameter list in which a parameter has the convention
`deinit`, or more than one has `out` (`checkOuts`), which only the `self` of
`__init__`/`__deinit__` and the result of a function or a method may have.
The result is one `out` parameter; a free function's `out` named `self` is
outside the subset (`MojoGrimoire.Parse.Subset`), and a method's receiver
is checked by its own shape. -/
def checkConventions (fn : Name) (params : List Param) : Except CheckError Unit := do
  checkOuts fn params
  for prm in params do
    if prm.conv == .deinit then throw (.invalidConvention fn)

/-- Checks the parameters `qs` of the method, initializer or destructor
`fn` of the struct `s` one after the other, as Mojo resolves them: each
one's type is declarable; then, if its convention is `deinit`, it is of the
struct's type, `invalidSelf` otherwise; then its name is not one of the
names `seen` before it. So `(self, x: Int, x: Int, deinit y: Int)` repeats
`x`, and `(self, deinit x: Nope)` names an unknown type (#882, #1019). A
`deinit` parameter of the struct's type is rejected, `invalidConvention`,
unless `deinitSelf` holds: an initializer may not take one yet (#658). -/
def memberParams (prog : Program) (s fn : Name) (deinitSelf : Bool) :
    List Name → List Param → Except CheckError Unit
  | _, [] => pure ()
  | seen, q :: qs => do
    unless validTy prog q.ty do throw (typeError prog q.ty)
    if q.conv == .deinit then
      if q.ty != .struct s then throw (.invalidSelf fn)
      unless deinitSelf do throw (.invalidConvention fn)
    if seen.contains q.name then throw (.duplicate q.name)
    memberParams prog s fn deinitSelf (q.name :: seen) qs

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
    if prm.conv == .deinit && prm.ty != .struct s then throw (.invalidSelf fd.name)

/-- Checks the signature of a destructor of the struct `s`, named
`__deinit__` or `__del__`: one parameter, of the struct's type, passed
`deinit` or `var`, and no result, not even a reference to `None`. The
parameter may be named anything. The compiler first walks the parameters
(`memberParams`), and then reports a missing `self`, its type, a second
parameter, the result, and any convention but `deinit` or `var`. -/
def checkDeinitShape (prog : Program) (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  memberParams prog s fd.name true [] fd.params
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  if self.conv == .out then throw (.invalidSelf fd.name)
  unless self.ty == .struct s do throw (.invalidSelf fd.name)
  if fd.params.length > 1 then throw (.arityMismatch fd.name 1 fd.params.length)
  unless fd.result == .noneType && fd.origin.isNone do throw (.invalidReturn fd.name)
  unless self.conv == .deinit || self.conv == .owned do throw (.invalidSelf fd.name)

/-- Checks the destructor declarations of the struct `s` in source order:
each has the shape `checkDeinitShape` gives, and a second one whose own
shape holds is the redefinition of the first, `duplicate "__deinit__"`,
the name the compiler gives both. -/
def checkDeinitDecls (prog : Program) (s : Name) : List FunDecl → Except CheckError Unit
  | [] => pure ()
  | [fd] => checkDeinitShape prog s fd
  | fd :: fd2 :: _ => do
    checkDeinitShape prog s fd
    checkDeinitShape prog s fd2
    throw (.duplicate "__deinit__")

/-- Checks the receiver and the result of the initializer `fd` of the
struct `s`: its first parameter is `out self`, and it has no value or reference result. -/
def initReceiver (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  unless self == ⟨.out, "self", .struct s⟩ do throw (.invalidSelf fd.name)
  unless fd.result == .noneType && fd.origin.isNone do throw (.invalidReturn fd.name)

/-- Checks the shape of the initializer `fd` of the struct `s`: its first
parameter is `out self`, it returns nothing (`initReceiver`), and no other
parameter is `out` or `deinit`. -/
def checkInitShape (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  initReceiver s fd
  checkConventions fd.name fd.params.tail

end MojoGrimoire.Check
