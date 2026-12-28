import MojoGrimoire.Core.Program

/-!
The ways the static checker rejects a program. Each rejection names a class
of error and the declaration it was found in. The classes are what the
conformance suite compares with the compiler's diagnostics; the compiler's
wording is not compared.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The classes of error that the checker reports. `unknownVariable` covers
an undeclared name whether read or called (#126). `unknownAttribute` is a
field or a method that the type named `ty` does not have: the compiler
reports both alike, so the model does not tell them apart. For the same
reason, `noMatchingInit` is any initialization of the type `ty` whose
arguments fit no initializer: a construction `S(…)` with a wrong number of
arguments or a wrong one, a literal whose elements do not fit the list or
array it initializes, or that initializes another type,
`List[u](e₁, …, eₙ)`, and a call of the built-in `len` that no overload
fits, of its one argument's type, or of `unknown` for another number of
arguments (#190). `transferFromElement` is a transfer out of an element
of a list or an array, or through a reference bound with `ref`: the compiler
reports both alike, as an expression with no origin of its own.
`noMatchingMethod` is a call of the method or operator `method` that has
several overloads, none of which its arguments fit, a wrong number of them
included: the compiler reports only that none fits (#88).
`ambiguousCall` is a call of the program's own overloaded function or
method `callee` that two of its declarations fit equally well (#761).
`missingMethod` is a method that an operator or a call needs and the type
`ty` lacks: an operator's method on its operand, `__call__` on a
variable that is called (#176), or `__getitem__` on a struct that declares
`__setitem__`, whose subscript is assigned to (#296). `violatedConstraint` is a call of the
method `method` of the type `ty` whose constraint on `ty`'s parameters
fails: two arrays compared whose element type does not conform to the
trait that the operator needs (#166), searching for a value when the
element lacks equality or list iteration requires copying (#194, #1178),
and the copy of a list or an array
whose element type does not conform to `Copyable` (#428). `uncopyableField` is the field `field`, of
type `ty`, of a struct `struct` that declares `Copyable` but whose `ty`
cannot be copied, or declares `ImplicitlyCopyable` but whose `ty` cannot
be copied implicitly: the compiler cannot synthesize the struct's copy
initializer from its fields (#164). `traitConformance` is a struct
`struct` that breaks a rule of the trait `trait` that it declares, such as
a `TrivialRegisterPassable` struct with a field that is not
register-passable or with a destructor (#217), a missing strict order,
or a field that prevents equality from being derived (#194). `valueAsType` is a type written as
the name `name` that a variable or a parameter in scope hides
(`MojoGrimoire.Core.hiddenTy`): the compiler reports the variable's value
where it expects a type (#193). `immutablePlace` is a place `p` that may
not change where a change needs it, or a temporary passed `mut` to the
callee `p`: the compiler reports both alike (#81). `notAPlace` is an
expression that the checker cannot locate where a `ref` binding or an
expression statement needs a location: a subscript read late as an origin
argument (#378), or a reference returned through one bound to a temporary
(#379). `unhandledError` is a `try` none of whose handlers
takes a type of error that its body raises, and `noCommonError` a handler for the
rest that errors of two types with nothing in common reach (#1918). `notInLoop` is a `break` or a `continue`, written `keyword`, that
no loop holds: the compiler reports both alike, and the human ruled on
2026-12-09 that they are one class (#276). `notMovable` is a transfer out of
a value of the type `ty`, a type parameter whose bound does not give
`Movable`, and `missingExplicitDestruction` the value named `name`, a
variable or `(expression temporary)`, of such a type parameter, whose
bound does not give `Deinitable`, left where it would be destroyed: the
human ruled on 2026-12-16 that both are classes of their own (#1333).
`unexpectedKeyword` is an argument given by the keyword `name` that fills
no parameter, a class of its own by the ruling of 2026-12-21 (#1740).
`invalidPattern` is a pattern that is none, or that no value of its type
fits, `invalidCase` the declaration of a case that its type cannot have,
`caseWithoutType` a case `.c` where no type is expected, and
`guardFallsThrough` the block of a `guard` that a way leaves at its end: they
are classes of their own (#1810).
`conflictingSignature` is a second call of the C function `name` that passes or
takes values of other kinds than the first one, a class of its own (#1907).
`badUnpack` is `*e` in a call that does not take any number of arguments in
its place (#1917).
`consumingManager` is a `with` on a value of the type `struct`, whose
`__enter__` consumes it although an `__exit__` waits for it (#1821).
The next five are errors that only compile-time code has (#1814).
`unprovenConstraint` is a `where` clause of `callee` that nothing at the call
shows to hold, while one that is known not to hold is `violatedConstraint`, and so is a
`comptime assert` that fails. `notMaterializable` is a use, in the running
program, of a constant of the type `ty`, which is not copied implicitly.
`failedEvaluation` is code that fails when it runs at compile time.
`transferFromConstant` is a transfer out of `p`, which names a constant or a
type. `typeAsValue` is the name of a type as the value of the variable `name`,
which only a constant can hold, or the type `name` in a t-string (#1597). `invalidParameter` is a parameter
`name` in brackets that has no type, or one with no default value after one
that has one.
`invalidDecorator` is the decorator `name` on a declaration that cannot have
it, with arguments that it does not take, or beside one that contradicts it,
and `inlinedRecursion` is the function `callee`, which is always inlined and
calls itself. `unavailableFunction` is a use of the function `callee`, which is
`@unavailable` (#1819).
Two are errors of what a function inside another uses (#937). `invalidCapture`
is an entry of a capture list that names no variable, or says `^` without
`var`, and `notCaptured` is a use of `name`, a variable of the function around
it that it does not capture, or the function itself.
`settled` is no class of its own: while a literal is checked, it marks the error
`error` of an element, which typing the elements again would only find again
(`MojoGrimoire.Check.ElemOrder`, #335). The check of the literal takes the mark off. -/
inductive CheckError where
  | unknownVariable (name : Name)
  | unknownStruct (name : Name)
  | unknownAttribute (ty attr : Name)
  | duplicate (name : Name)
  | invalidType (ty : Ty)
  | valueAsType (name : Name)
  | recursiveStruct (name : Name)
  | uncopyableField (struct field : Name) (ty : Ty)
  | traitConformance (struct trait : Name)
  | typeMismatch (expected actual : Ty)
  | notAList (ty : Ty)
  | negativeIndex (p : Place)
  | constantIndexOutOfBounds (p : Place)
  | notPrintable (ty : Ty)
  | arityMismatch (callee : Name) (expected actual : Nat)
  | noMatchingInit (ty : Ty)
  | noMatchingMethod (method : Name)
  | ambiguousCall (callee : Name)
  | ambiguousStringLength
  | ambiguousStringIndex
  | ambiguousStringSlice
  | missingMethod (ty : Ty) (method : Name)
  | violatedConstraint (ty : Ty) (method : Name)
  | invalidConvention (name : Name)
  | invalidSelf (name : Name)
  | notAMethod (name : Name)
  | uninitializedUse (p : Place)
  | implicitCopy (ty : Ty)
  | notCopyable (ty : Ty)
  | transferFromBorrowed (p : Place)
  | transferFromElement (p : Place)
  | immutablePlace (p : Place)
  | notAPlace (callee : Name)
  | argumentExclusivity (p : Place)
  | uninitializedAtExit (name : Name)
  | partiallyDestroyed (name : Name)
  | missingReturn (name : Name)
  | invalidReturn (name : Name)
  | noMain
  | notAReference
  | invalidOrigin (name : Name)
  | escapingReference (name : Name)
  | invalidatedReference (p : Place)
  | notInLoop (keyword : Name)
  | unsupportedBoundMethod (name : Name)
  | raisingCall
  | unhandledError
  | noCommonError
  | notMovable (ty : Ty)
  | missingExplicitDestruction (name : Name)
  | unexpectedKeyword (name : Name)
  | invalidPattern (what : String)
  | invalidCase (type : Name) (what : String)
  | caseWithoutType
  | guardFallsThrough
  | conflictingSignature (name : Name)
  | badUnpack
  | consumingManager (struct : Name)
  | unprovenConstraint (callee : Name)
  | notMaterializable (ty : Ty)
  | failedEvaluation
  | transferFromConstant (p : Place)
  | typeAsValue (name : Name)
  | invalidParameter (name : Name)
  | invalidDecorator (name : Name)
  | inlinedRecursion (callee : Name)
  | unavailableFunction (callee : Name)
  | invalidCapture (entry : String)
  | notCaptured (name : Name)
  | settled (built : Bool) (error : CheckError)
  deriving BEq

/-- A rejection: the error, and the declaration it was found in, a function,
a method written `S.m`, or `S` for a struct's own declaration; empty for an
error about the whole program. -/
structure Rejection where
  decl : Name
  error : CheckError
  deriving BEq

/-- The error that a program with the fault is rejected for. -/
def _root_.MojoGrimoire.Core.CaseFault.error : CaseFault → CheckError
  | .pattern what => .invalidPattern what
  | .member t x => .unknownAttribute t x
  | .value x => .valueAsType x
  | .type x => .invalidType (.struct x)
  | .untyped => .caseWithoutType
  | .unreferable => .escapingReference "ref"
  | .unset => .uninitializedUse (.var "(expression temporary)")
  | .unindexed t => .notAList (.struct t)
  | .unsliced => .typeMismatch .int (.struct "Slice")
  | .unfit t => .typeMismatch (.struct t) .unknown
  | .unbound f => .arityMismatch f 1 0

end MojoGrimoire.Check
