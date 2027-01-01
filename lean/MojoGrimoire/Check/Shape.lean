import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.ProvenTypes
import MojoGrimoire.Check.Places
import MojoGrimoire.Check.Decorators
import MojoGrimoire.Core.LibraryExtension

/-!
The shapes of declarations: the conventions the parameters of a free
function, a method and an initializer may have, checked on each
declaration alone, before its body. A free function may not be named as a
method that the compiler requires, a function or a method takes one `out`
parameter at most, and a method's first input is its receiver.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the parameter `p` has a type that it may be declared with: `None` is
one for an `out` parameter, whose function has no result to give (#1599). A
method of a type of the library may take a function with a `ref` parameter
(`held`, #934). -/
def validParam (prog : Program) (p : Param) (held := false) : Bool :=
  p.conv == .out && p.ty == .noneType || validTy prog p.ty held

/-- Rejects free functions with initializer, destructor or method-only
operator names. At the declaration or first lookup the name is checked
before the signature, including the number of operands (#1174). -/
def checkFunctionName (fd : FunDecl) : Except CheckError Unit :=
  if fd.name == "__init__" || fd.name == "__deinit__" || fd.name == "__del__" ||
      methodOnlyOperator fd.name then
    throw (.notAMethod fd.name)
  else pure ()

/-- Rejects a method of an extension with a name that a free function may not have either: that of a
destructor or of an operator that is only a method's (#2503). -/
def checkExtensionName (fd : FunDecl) : Except CheckError Unit :=
  if fd.name.startsWith "__deinit__" || baseName fd.name == "__del__" || methodOnlyOperator (baseName fd.name) || fd.name == "__mlir_i1__" then throw (.notAMethod (baseName fd.name)) else pure ()

/-- Rejects the method `fd` of the struct `s` when it is an operator that takes another number of operands or has a
result that it may not have (`operatorMisfit`). Between the two comes the name of a method of an extension
(`checkExtensionName`). -/
def checkOperator (prog : Program) (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  let misfit := operatorMisfit fd
  if let some err@(.arityMismatch ..) := misfit then throw err
  if (prog.extensionOf (s ++ "." ++ fd.name)).isSome then checkExtensionName fd
  if let some err := misfit then throw err

/-- Rejects the function `fd` as `checkExtensionName` does where it is a method that an extension gives a type of the
library. -/
def checkLibraryMember (prog : Program) (fd : FunDecl) : Except CheckError Unit :=
  if (prog.extensionOf fd.name).isNone then pure () else
  match libraryMember? prog.mark (baseName fd.name) with
  | some m => checkExtensionName { fd with name := m }
  | none => pure ()

/-- Whether a free function named `m` is checked by `checkSpecialFunction`. -/
def specialFunction (m : Name) : Bool :=
  m == "__new__" || (operatorArity m).isSome && !methodOnlyOperator m

/-- Rejects a free function with the name of an operator that is not only a
method's, an in-place one or `__await__`, when it takes another number of
operands than the operator, or has a result that it may not have, as a method
of the name is (`operatorMisfit`), and one named `__new__`, which no
declaration may be (#1596). -/
def checkSpecialFunction (fd : FunDecl) : Except CheckError Unit := do
  if fd.name == "__new__" then throw (.invalidSelf fd.name)
  if specialFunction fd.name then (operatorMisfit fd).forM throw

/-- Rejects a parameter list in which more than one parameter has the
convention `out`: a function has one result. -/
def checkOuts (fn : Name) (params : List Param) : Except CheckError Unit :=
  if (params.filter (·.conv == .out)).length > 1 then throw (.invalidConvention fn) else pure ()

/-- Whether `fn` is a function of the library that ends its first argument, as a method with `deinit self` ends
its receiver: `deinit_with` with a closure (#2051). -/
def endsArgument (fn : Name) : Bool := fn.startsWith "$ownerEachClosure"

/-- Rejects a parameter list in which a parameter has the convention
`deinit`, or more than one has `out` (`checkOuts`), which only the `self` of
`__init__`/`__deinit__` and the result of a function or a method may have.
The result is one `out` parameter; a free function's `out` named `self` is
outside the subset (`MojoGrimoire.Parse.Subset`), and a method's receiver
is checked by its own shape. -/
def checkConventions (fn : Name) (params : List Param) : Except CheckError Unit := do
  checkOuts fn params
  for prm in params do
    if prm.conv == .deinit && !endsArgument fn then throw (.invalidConvention fn)

/-- What rejects a signature before its names resolve: an `abi` that names no
conventions (#1907), and then an unnamed parameter after a named one in any
function type in the signature (#1409). -/
def checkParamOrder (fd : FunDecl) : Except CheckError Unit := do
  if let .abi text := fd.effect then throw (abiError text)
  for p in fd.params do
    if badParamOrder p.ty then throw (.invalidType p.ty)
  if badParamOrder fd.result then throw (.invalidType fd.result)

/-- Resolve a member parameter's type before checking that a `deinit`
parameter has the enclosing struct's type (#1019), which no `*xs` has. -/
def memberParam (prog : Program) (s fn : Name) (q : Param) : Except CheckError Unit := do
  unless validParam prog q (isAppliedName s) || onlyUnproven prog q.ty do throw (typeError prog q.ty)
  if q.conv == .deinit && (!isOwn s q.ty || standsForPack q.name) then throw (.invalidSelf fn)

/-- A method or destructor resolves each parameter before checking its
name against the ones seen so far. Initializers also record the declarations
reached by each parameter (`initParams`). -/
def memberParams (prog : Program) (s fn : Name) : List Name → List Param → Except CheckError Unit
  | _, [] => pure ()
  | seen, q :: qs => do
    memberParam prog s fn q
    if seen.contains q.name then throw (.duplicate q.name)
    memberParams prog s fn (q.name :: seen) qs

/-- An instance method's receiver is the first input, of the struct's
type, whatever its name. A leading `out` is followed by that input. A
method has at most one `out` parameter. The special `out self` still
takes the struct's type here and has type `None` in the body
(`outSelfState`). A later `deinit` parameter also has the struct's type.
A static method has no receiver. No struct has a method `__new__` (#1596). -/
def checkMethodShape (s : Name) (fd : FunDecl) (static : Bool := false) :
    Except CheckError Unit := do
  if fd.name == "__new__" then throw (.invalidSelf fd.name)
  unless static do
    let some first := fd.params.head? | throw (.invalidSelf fd.name)
    if first.conv == .out then
      if first.name == "self" && !isOwn s first.ty then throw (.invalidSelf fd.name)
      if fd.result != .noneType then throw (.invalidReturn fd.name)
      let some next := fd.params.tail.head? | throw (.invalidSelf fd.name)
      unless isOwn s next.ty do throw (.invalidSelf fd.name)
    else unless isOwn s first.ty do throw (.invalidSelf fd.name)
  if (fd.params.filter (·.conv == .out)).length > 1 then throw (.invalidConvention fd.name)
  for prm in fd.params.tail do
    if prm.conv == .deinit && !isOwn s prm.ty then throw (.invalidSelf fd.name)

/-- Checks the signature of a destructor of the struct `s`, named
`__deinit__` or `__del__`: one parameter, of the struct's type, passed
`deinit` or `var`, and no result, not even a reference to `None`. The
parameter may be named anything. The compiler first walks the parameters
(`memberParams`), and then reports a missing `self`, its type, a second
parameter, `raises`, the result, any convention but `deinit` or `var`, and a wrong
decorator (`allDecorators`). -/
def checkDeinitShape (prog : Program) (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  checkParamOrder fd
  memberParams prog s fd.name [] fd.params
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  if self.conv == .out then throw (.invalidSelf fd.name)
  unless isOwn s self.ty do throw (.invalidSelf fd.name)
  if fd.params.length > 1 then throw (.arityMismatch fd.name 1 fd.params.length)
  if fd.raises then throw (.invalidReturn fd.name)
  unless fd.result == .noneType && fd.origin.isNone do throw (.invalidReturn fd.name)
  if fd.raises != .none then throw (.invalidReturn fd.name)
  unless self.conv == .deinit || self.conv == .owned do throw (.invalidSelf fd.name)
  allDecorators prog .method (s ++ "." ++ fd.name)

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
  checkParamOrder fd
  let some self := fd.params.head? | throw (.invalidSelf fd.name)
  unless self.conv == .out && self.name == "self" && isOwn s self.ty do throw (.invalidSelf fd.name)
  unless fd.result == .noneType && fd.origin.isNone do throw (.invalidReturn fd.name)

/-- Checks the shape of the initializer `fd` of the struct `s`: its first
parameter is `out self`, it returns nothing (`initReceiver`), no other
parameter is `out`, and one passed `deinit` has the struct's type, as the
move initializer's has (#658, #1594). -/
def checkInitShape (s : Name) (fd : FunDecl) : Except CheckError Unit := do
  initReceiver s fd
  checkOuts fd.name fd.params.tail
  for prm in fd.params.tail do
    if prm.conv == .deinit && !isOwn s prm.ty then throw (.invalidConvention fd.name)

end MojoGrimoire.Check
