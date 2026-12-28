import VersoManual
import MojoGrimoire.Check.Errors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Errors`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Errors: readable blocks" =>

:::moduleDocs
:::

The ways validation rejects a program. Each rejection names a class
of error and the declaration it was found in. Each class stands for a
kind of Mojo's diagnostics; Mojo's wording is not specified.

:::readable MojoGrimoire.Check.CheckError
*Definition: the classes of error.* Validation rejects a program with one
of these classes, each with the names or types it concerns. `settled` is no
class: it marks an error while the literal that holds it is checked ("The
order of a literal's errors"). The classes are:

* a request for a String length, index or contiguous slice without a
  choice of unit (`ambiguousStringLength`, `ambiguousStringIndex` or
  `ambiguousStringSlice`),

* a bound method used as a closure (`unsupportedBoundMethod`),

* a raising call or a `raise` without permission to propagate or a
  handler to catch it, or a bare `raise` without a current error
  (`raisingCall`), a `try` whose body can raise a type of error that none of its
  handlers takes (`unhandledError`), and a handler for the rest that errors of
  types with nothing in common reach (`noCommonError`),

* type parameters: a transfer out of a value of a type parameter whose
  bound does not give `Movable` (`notMovable`), and a value of one whose
  bound does not give `Deinitable` left where it would be destroyed
  (`missingExplicitDestruction`),

* names: an undeclared name read as a variable, called as a function or
  used as a type (`unknownVariable`), a missing struct when looking up a
  member (`unknownStruct`), a field or a method that
  a type does not have (`unknownAttribute`, one class, since Mojo
  reports both alike), and a name declared twice where it must be unique
  (`duplicate`);
* types: a type that may not be declared, such as that of string literals
  (`invalidType`), a type written as a name that a variable or a
  parameter in scope hides, where Mojo finds a value
  (`valueAsType`), a struct on a cycle of fields none of which holds the next
  struct through a list (`recursiveStruct`), a type other than the one expected
  (`typeMismatch`), such as a bare `return` where the result type is not
  $`\mathsf{None}`, an index into a
  value without a subscript operation
  (`notAList`), an index that
  Mojo computes when it compiles the program and that is negative
  (`negativeIndex`) or, into an array or an $`\mathsf{Int}`, past its last element
  (`constantIndexOutOfBounds`), a value that
  `print` cannot print (`notPrintable`), a call with the wrong number of
  arguments (`arityMismatch`), an argument given by a keyword that fills
  no parameter (`unexpectedKeyword`), `*e` in a call that cannot take it
  (`badUnpack`), a call of a C function that passes or
  takes values of other kinds than an earlier one (`conflictingSignature`), and
  an initialization of a type whose
  arguments fit no initializer (`noMatchingInit`, one class however they
  misfit, since Mojo reports them alike): a construction with
  wrong arguments, a literal that does not fit the list or array it
  initializes, or that initializes another type, `List[u](e1, …, en)`,
  and a call of the built-in `len` that no overload fits, a call of a method or an operator with several overloads, none of which
  its arguments fit, a wrong number of them included (`noMatchingMethod`,
  one class for the same reason), a call of a program's own overloaded
  function or method that two of its declarations fit equally well
  (`ambiguousCall`), and a method that a type lacks, an
  operator's on its operand's type, `__call__` on a variable that is
  called, or `__getitem__` on a struct with a setter whose subscript is
  assigned to (`missingMethod`), and a call of a method whose constraint
  on its type's parameters fails, two arrays compared whose element type
  does not conform to the operator's trait, and `.copy()` of a list or an
  array whose element type cannot be copied, a search on elements that
  lack equality or list iteration on noncopyable elements
  (`violatedConstraint`);
* declarations: a parameter of a convention its function may not have
  (`invalidConvention`), a method or initializer whose `self` is wrong
  (`invalidSelf`), a free function named `__init__` or `__deinit__`, a name
  that only a method has (`notAMethod`), a field of a struct that declares `Copyable`, or
  `ImplicitlyCopyable`, whose type cannot be copied, or not implicitly
  (`uncopyableField`), a struct that breaks a rule of a trait it
  declares, such as a `TrivialRegisterPassable` one with a field that is
  not register-passable or with a destructor, a `Comparable` struct
  without strict order, or a struct whose field prevents derivation of
  equality (`traitConformance`), a `with` on a value of a type whose
  `__enter__` consumes it although its `__exit__` needs it
  (`consumingManager`), an `__init__` that declares a result
  (`invalidReturn`), a function with a result that can end without
  returning (`missingReturn`), a program with no `main` (`noMain`), and
  an origin that names a parameter not passed as a
  location (`invalidOrigin`);
* ownership: a use of a part that is not initialized, such as a loop
  body that moves a value from before the loop, or a function's `out`
  result that the body leaves without a value (`uninitializedUse`), an implicit copy of a value that is not implicitly
  copyable (`implicitCopy`), `.copy()` of a struct that is not copyable
  (`notCopyable`), a transfer out of a value the function does not own
  (`transferFromBorrowed`) or out of an element of a list or an array,
  through a reference bound with `ref`, or out of a subscript of a
  struct (`transferFromElement`), a
  change to a place the function may not change, or a temporary passed
  `mut`, which Mojo reports alike (`immutablePlace`), a
  temporary origin argument of a returned call (`notAPlace`), a
  `mut` argument that aliases
  another argument, an assignment that builds a String in a conflicting
  borrowed place or a call that builds its result into an element of
  a list it changes
  (`argumentExclusivity`), a `mut` parameter or the `self` of `__init__`
  not wholly initialized when the function returns
  (`uninitializedAtExit`), and a struct that ends or is overwritten with
  a field moved out and not assigned again, or partly built, with a field
  never assigned or moved out while it holds another (`partiallyDestroyed`);
* references: a `ref` binding to something that is not a location
  (`notAReference`), a binding that lacks a memory origin or a returned
  reference that may point outside the function's origin (`escapingReference`), and a use of a reference into
  an element of a list after the list changed (`invalidatedReference`);
* loops: a `break` or a `continue` that no loop holds (`notInLoop`, one
  class for both, named by its keyword);
* pattern matching: a pattern that is none or that fits no value of its type
  (`invalidPattern`), a case that its type cannot declare (`invalidCase`), a case
  `.c` where no type is expected (`caseWithoutType`), and the block of a `guard`
  whose end can be reached (`guardFallsThrough`);
* compile-time code: a `where` clause that nothing at the call shows to hold
  (`unprovenConstraint`), a use in the running program of a constant that is
  not copied implicitly (`notMaterializable`), code that fails when it runs at
  compile time (`failedEvaluation`), a transfer out of a constant or a type
  (`transferFromConstant`), the name of a type as the value of a variable, which
  only a constant can hold, or in a t-string (`typeAsValue`), and a parameter in brackets with no type, or with
  no default value after one that has one (`invalidParameter`);
* decorators: one that its declaration cannot have, whose arguments it does
  not take, or that contradicts another (`invalidDecorator`), and a function
  that is always inlined and calls itself (`inlinedRecursion`), or a use of one that
  is `@unavailable` (`unavailableFunction`);
* functions inside functions: an entry of a capture list that names no
  variable, or says `^` without `var` (`invalidCapture`), and a use of a
  variable of the function around it that a function does not capture, or of
  the function itself (`notCaptured`).
:::

:::readable MojoGrimoire.Check.Rejection
*Definition: a rejection.* A rejection is a class of error and the
declaration it was found in: a function `f`, a method `S.m`, an
initializer `S.__init__`, a destructor `S.__deinit__`, a struct `S` for
its fields, or nothing for an error about the whole program.
:::

:::readable MojoGrimoire.Core.CaseFault.error
*Definition: the errors of patterns and cases.* A pattern that is none or fits
no value of the type is `invalidPattern`, a case or a field that the type lacks
`unknownAttribute`, a value written for the type of a pattern `valueAsType`, and an
unknown name there `invalidType`. A case with no type is `caseWithoutType`, and a
reference to a new value used by value `escapingReference`.
:::

```pins
MojoGrimoire.Core.CaseFault.error 7610870487270130472

MojoGrimoire.Check.CheckError 15145627217710413712

MojoGrimoire.Check.Rejection 11806667538347354827
```
