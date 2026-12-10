# Current decisions: semantics

This page records the reference and the rules of the model. Companion
pages cover [references](semantics-references.md),
[references invalidated by a change](semantics-references-invalidation.md),
[lists and
arrays](semantics-lists.md), [indexing an `Int`](semantics-int-index.md),
[operators and calls on structs](semantics-operators.md),
[comparisons](semantics-comparisons.md), [transfers that do not
move](semantics-transfers.md), [the parser and
driver](semantics-parser.md), [constructs outside the
subset](semantics-subset.md), [error order](semantics-error-order.md),
[the order inside a place](semantics-error-order-place.md),
[the order of type errors](semantics-error-order-types.md),
[the depth of calls](semantics-call-depth.md) and
[soundness](semantics-soundness.md).

## The reference

The open-source Mojo compiler at a pinned version is the reference
(ADR-2026-11-15-1907). The pin is the nightly `1.3.0.dev2026111905`,
`MojoGrimoire.referenceMojo`, which reports
`Mojo 1.3.0.dev2026111905 (a549e6a6)`. `scripts/install-mojo.sh` installs
its wheel from Modular's nightly index and refuses it unless the wheels of
the driver, the compiler and the standard library have their pinned sha256.
That build's own commit is not public; the source is read at the nearest
public commit of `modular/modular`, `10c54f6f5b`, "[Release] Pin lockfiles
to Mojo 1.3.0.dev2026111905". The pin moves forward to newer nightlies, one
PR per move, by the steps of
[conformance.md](conformance.md#moving-the-pin). The human chose the
1.2 release line on 2026-11-15, and on 2026-11-19 moved the pin to the
latest nightly, as a wheel (#160). The model follows the compiler,
and [the decision log](../conformance/decision-log.md) records each place
where it departs, each a compiler bug
([conformance.md](conformance.md#the-decision-log)).

Rejected: testing against the compiler's tip, where expected results would go
stale with no change on our side. Also rejected: building the nightly from
source at a public commit, as the pin on 1.2.0 did, which gives a compiler
other than the one Modular ships, in about 25 minutes.

## Independence

The model is independent of the Isabelle formalisation `utting/mojo-semantics`
(ADR-2026-11-15-1908). It guides the Lean model: its definitions and the
statements of its theorems, such as its soundness theorem, may be used as
targets, which we state in our own terms and prove in Lean. Nothing here
calls, imports, vendors or mechanically translates it, and its test suite is
not copied. The compiler, not the Isabelle model, is the oracle. The human
ruled this on 2026-11-15.

Rejected: porting the Isabelle model and its suite, which would tie the
project to another codebase and to a suite with no licence.

## Scope of v1

v1 covers ownership and value semantics, structs, methods, lists, control
flow, integer and SIMD arithmetic, the static checker and the run-time
semantics, and a soundness theorem: accepted programs never fail with an
ownership or type error. Compile-time parameters and `comptime` evaluation,
Python interop, async, GPU kernels and codegen correctness are out of v1.

## Soundness

The soundness theorem is stated once, for the whole language, with a
predicate that names the fragment it covers so far
([semantics-soundness.md](semantics-soundness.md), ADR-2026-12-03-1316).
Epic #30 widens the fragment issue by issue. It is proved for programs
of `Int` and `Bool` functions (`soundScalarFunctions`, #32, #33):

- `read`, `var` and `mut` parameters, calls as statements and inside
  expressions, recursion, and `return` with and without a value;
- argument exclusivity: an accepted call passes distinct variables to
  its `mut` parameters;
- the order of evaluation: the operands of an arithmetic operator or a
  comparison, a call's arguments and `print`'s arguments are evaluated
  left to right, and read only once every one is evaluated; `and` and
  `or` read their left operand first, and run the right one only when
  the left one does not decide;
- the frame of a call: a call changes, of its caller's state, only the
  variables passed `mut`, each to another value of its type. An `Int` or
  `Bool` passed to a `var` parameter is a copy, so the callee owns no
  cell of the caller.

Since the first step of #34, such a program may also declare structs
with no destructor, which elaboration leaves as they are and which no
call in a function body reaches
([structs.md](semantics-soundness/structs.md)). It is proved too for
functions that also declare locals of type `List[Int]` and `List[Bool]`,
each from a literal or `List[u]()`, and read them through `len`
(`soundListFunctions`, [list-locals.md](semantics-soundness/list-locals.md)),
or read and change their elements (`soundListFunctionsV2`), beside
such structs. The literal's elements are evaluated left to right and read
once every one is evaluated. Elaboration inserts nothing for these
lists, which need no destruction. `soundStructFunctions` also covers
read-only struct parameters, reads of their scalar fields and fieldwise
constructions passed as arguments (#34). The rest of structs, copies
and moves (#34), destruction (#35), lists (#36) and references (#37) come next,
and with #37 the fragment is the whole language
([scalar-functions.md](semantics-soundness/scalar-functions.md)).

## The static checker

The checker, `MojoGrimoire.Check`, accepts a program of the core calculus
or rejects it with a class of error, `CheckError`. The conformance suite
compares these classes with the compiler's diagnostics, not their wording.
Each choice below was made from Mojo's manual at the pin, and checked
against the compiler when the suite recorded its results (#25): where the
two disagree, the model follows the compiler.

- Initialization is tracked per part of a variable: a field may be moved
  out and initialized again. The compiler destroys a struct whole, so a
  field moved out with `^` must be assigned again, at exactly its path,
  before the struct ends or a part above the field is assigned, unless
  nothing of the struct is left to destroy (see the bullet on structs
  built field by field below). Using the
  struct's other fields in between is allowed. Otherwise the program is
  rejected as `partiallyDestroyed`, which covers both of the compiler's
  messages: "destroyed out of the middle of a value" and "cannot be
  consumed, because ... is used later". The checker cannot tell which one
  the compiler gives, since that depends on what follows (#39). Nor may
  any struct end partly built, on some path, with a field never assigned
  while it holds another (D-0003, see below). Inside `__deinit__`, `self`'s own fields may
  stay moved out, but not fields of its fields. After moving `self.a`,
  rebuilding it through `self.a.i` is `partiallyDestroyed` even if `i` is
  its only field. Replacing `self.a` whole succeeds (#38).
- Until a field moved out is assigned again at its path, the compiler
  reports a use of it, or of a part above it, as `uninitializedUse`, even
  after each of its sub-fields was assigned. The same holds for a loop
  body that leaves such a field moved out, and for overwriting the struct
  through a reference.
- A transfer `p^` that does not move, of an `Int`, a `Bool` or `None`,
  followed by a field or a method, or on an operand that a comparison
  borrows, is on [semantics-transfers.md](semantics-transfers.md).
- A temporary passed `mut` is `immutablePlace`, as the compiler reports
  it, a value that may not change (#81): a literal, a call's result, a
  construction, an operation, `p^` of a value the function owns, a call
  that returns a reference from a temporary origin argument, and the
  operand of an operator method that takes it `mut` ("value passed to
  mutable argument 'A' must be mutable", or "invalid use of mutating
  method on rvalue"; `rejected/mut_temporary_*`). So is the operand of
  a `__bool__` that takes it `mut` in `and`, `or` and `not`, whose left
  operand's test comes before the right operand's errors and before the
  copy of either operand into the result (#357, #362), but for an `if`
  or `while` condition, which the model rejects as `typeMismatch` (#195,
  [semantics-operators.md](semantics-operators.md#what-is-not-yet-modelled)).
  `notAPlace` is left for an expression that the checker cannot locate
  where a `ref` binding or an expression statement needs a location
  (#378, #379); a return of a temporary origin argument is
  `escapingReference`, as the compiler reports it (#366). A method
  call, a subscript or a field of a temporary, such as `A(1).bump()` or
  `bump(In(3).n)`, is outside the subset (#206), and the pin reports it
  `immutablePlace` too.
- An assignment without `var`, `x = e` or `x op= e`, to a name of the
  standard library's prelude that no variable or parameter in scope has
  is `immutablePlace`, before its value is typed, as the compiler reports
  "expression must be mutable" (#411). The names, `preludeNames`, are
  those the model knows (`len`, `print`, `range`, `Int`, `Bool`, `None`,
  `NoneType`, `Array`, `Copyable`, `Movable`, `ImplicitlyCopyable`,
  `TrivialRegisterPassable`), `abs` and `min`, which #243 brings in,
  `max`, `pow`, `StringLiteral`, `Writable`, and the types, traits and
  functions probed for #436 (`Dict`, `Optional`, `Float64`, `UInt`, `Tuple`,
  `Span`, `Error`, `Some`, `Equatable`, `Hashable`, `ord`, `chr`, `hash`,
  `swap`, `repr`, `reversed`, `enumerate`, `zip`, `input`). The excluded
  prelude names `Set`, `Stringable`, `isinstance` and `sum` keep the
  compiler's implicit-declaration behaviour and `unknownVariable`, while
  `String` keeps its #243 verdict and is outside the subset. `List = e`
  exits 3,
  since the parser reads `List` as a type. A name of no declaration keeps
  `unknownVariable`, as the compiler's "implicit declaration" has no class.
  A struct or a function of the program, whatever its name, is
  `immutablePlace` when it is the target of an assignment (#431), as is a
  subscript of a prelude name, `len[0] = 5`: an index
  expression's own error comes first, then `immutablePlace` before the
  index's misfit and before the value. A field of such a declaration,
  `len.x = 5` or `P.x = 5`, keeps `unknownVariable`, where the pin's
  messages have no class. Any other use of a function's name as a value
  exits 3 (#409), as does a subscript of one, `f[0] = 1`, where the pin
  says `immutablePlace`.
- A struct variable declared without a value may be built field by field
  (#51). Mojo never counts such a struct, or a part built so, as
  initialized whole, even once every field is assigned: using it whole is
  `uninitializedUse`, as the compiler reports "used with all fields
  manually initialized". The `self` of `__init__` is the exception. A
  strict drop inserted after the last use of a struct built field by
  field accepts it once every field is initialized (#38). A
  variable that holds nothing may end with fields moved out, since
  nothing of it is destroyed; one that still holds a part may not. A
  field moved out of a part that was held whole, or whose inside was
  assigned while it was held whole, must still be assigned again before
  the variable ends, and so must a variable moved out whole and then
  given some of its fields. A part moved out and then given some of its
  fields may not be assigned whole. The checker tracks this with the
  parts that may hold a value, the touched parts and the pieces of
  `MojoGrimoire.Check.VarState`. A variable, or a part assigned whole,
  may not end partly built, with a field never assigned while it holds
  another, however it got there: built in one branch of an `if` only,
  even wholly, or in a loop, and with fields that are all `Int`s too. The
  compiler accepts these and destroys the fields never assigned, a
  compiler bug; the human ruled on 2026-11-19 that the fixed compiler
  rejects them, as it rejects a field moved out (R,
  [D-0003](../conformance/decision-log.md)), provisionally, until the
  human has discussed it with Modular. The `self` of `__init__` built
  wholly in one branch only is whole, and may be assigned whole after it,
  as the compiler accepts with clean output. A variable held whole whose
  field was moved out and assigned again is whole too. A field moved out after another
  field's last use (#144) and a field moved out in one branch while the
  other builds another field (#137) are such shapes. Each other rule
  follows the compiler on the probes recorded on #51, except a part moved
  out whole, refilled and emptied, then assigned whole, which the model
  rejects and the compiler accepts (#145). At a return, a `mut` parameter or a part of the `self` of
  `__init__` built field by field is not initialized; a `mut` parameter
  that is itself built so is `uninitializedUse`, as the compiler reports
  it.
- A place operand, of a call, an operator, a list literal or `print`, must
  still be initialized once every operand is evaluated, since the
  compiler reads it then: `f(a.id, g(a^))` uses `a.id` after its move.
  So must the origins of an operand that is a call returning a reference,
  which the compiler also reads then (#76; see
  [semantics-references.md](semantics-references.md)). A `ref` binding to
  a place, and a return of a reference, are no such read: a bare or field
  place may be moved away or never initialized, and only a later use of
  the reference is `uninitializedUse`, as the compiler does (#523). The
  container of a subscript is read while locating its element.
- `print` takes string literals and values it can write: `Int`, `Bool`,
  and lists and arrays of them, nested ones included (#41); other
  strings are outside the subset (#180). It reads a place by reference,
  so it copies nothing: a list may be printed from a `read` parameter or a
  `ref` binding. A struct, or a list or an array of
  structs, is rejected as `notPrintable`, as the compiler rejects a value
  that does not conform to `Writable`. A function or a struct of the
  program named `print` hides it, as a variable of that name does, and
  `print(…)` is then a call of it (#244). A call of `print` used where a
  value is expected has the type `None`, as the compiler types it: it may
  initialize a variable, be assigned, be returned from a `None`-returning
  function, and in a literal; `None` itself is still no value
  (#442, #183).
- Returns, the state at a return, and the receiver of a method that
  declares its `self` `out` are on
  [semantics-returns.md](semantics-returns.md).
- Argument exclusivity rejects a location passed `mut` or mutably to
  `ref` that overlaps another argument passed as a location (#381). The
  manual exempts `Int` and `Bool`, but the compiler rejects two aliasing
  `mut` arguments, or `ref` arguments passed mutably, of any type. An
  `Int`, a `Bool` or a `TrivialRegisterPassable` struct passed to a
  `read` parameter is copied, so it never clashes (#217).
- After an `if`, a part counts as initialized only when both branches leave
  it initialized. A loop body must leave initialized every part that was
  initialized before the loop, and before its condition, which runs
  again, so a part the condition moves out must be assigned again (#272);
  as the compiler does, the checker reports a body that does not as
  `uninitializedUse`. A part uninitialized before
  the loop may be assigned and moved out in each iteration. What the body
  moves out still counts in the next iteration, which the checker checks
  again from that state, and after the loop (#51).
- Only a struct has fields; a struct, a list and an array have methods,
  but `copy`, which a list and an array have whatever their elements, as
  do an `Int`, a `Bool` and a struct that can be copied; a list's or an
  array's copy of elements that cannot be copied fails the element
  constraint, `violatedConstraint`, and a struct that cannot be copied
  lacks it as `notCopyable`, and `None` as `unknownAttribute` (#410,
  #428, [semantics-lists.md](semantics-lists.md#lists)). An array and a
  list also have the comparison
  methods of their operators, which they may call by name with the same
  meaning: an array the six `__lt__`, `__le__`, `__gt__`, `__ge__`,
  `__eq__` and `__ne__`, and a list `__eq__` and `__ne__` (#236,
  [semantics-comparisons.md](semantics-comparisons.md#the-comparison-methods-by-name)).
  An `Int`'s and a `Bool`'s methods by name are not modelled yet. Another
  field or method that the type of its receiver lacks, whatever that
  type, is one class, `unknownAttribute`, named with the type's name: the
  compiler reports both as "has no attribute" (#42,
  [conformance-classes.md](conformance-classes.md#unknown-fields-and-methods)).
  A method call whose name is a field of the receiver's struct is a call
  of that field instead (#196), as below.
- An initialization whose arguments fit no initializer is one class,
  `noMatchingInit`, however they misfit: a construction `S(…)` with a
  wrong number of arguments, a wrong one, or a value passed to a `mut`
  parameter that is not a place or cannot change; a literal that does not
  fit the list or array it initializes, or that initializes a struct or a
  `Bool`; and `List[T](e1, …, en)`, unless it has one argument that is a
  list or an array of `T` that can be copied (#103). The
  compiler reports each as "no matching function in initialization" (#46,
  [conformance-classes.md](conformance-classes.md#initializations-that-fit-no-initializer)),
  or, when the one argument has the type it initializes, as "cannot
  construct ... with itself".
- A call of a method or an operator with several overloads, none of which
  its arguments fit, a wrong number of them included, is one class,
  `noMatchingMethod`: an operator whose left operand is an integer
  literal, or an expression made only of them, an index of a list or an
  array, and a list's `pop` (#88, #169). A method that a type lacks is
  `missingMethod`: an operator's on its operand's type, such as `+` on a
  `Bool`, a struct or an array, and `__call__` on a variable that is
  called. Within its scope a variable or a parameter hides, in a call, a
  function, `len`, `range`, `print` or a struct of its name, also before
  it is initialized (#176), and calls the struct's `__call__` when it
  declares one. In a type, it hides a type of its name: `valueAsType`
  (#193). A method call `p.f(…)` whose receiver's struct has no method
  `f` but a field `f` calls the field as a variable is called: the
  field's struct's `__call__`, on the place `p.f`, or `missingMethod` of
  the field's type and `__call__` once the arguments are typed; `p.copy()`
  too, when the struct has a field `copy` (#196). An operator or a
  call on a struct calls the method it declares
  ([semantics-operators.md](semantics-operators.md), #191); operator
  methods that a trait supplies are not yet modelled (#194). The checker finds a missing method from the
  operands' types before it reads them, as the compiler does
  ([conformance-classes.md](conformance-classes.md#calls-that-fit-no-overload-and-methods-a-type-lacks),
  [semantics-error-order.md](semantics-error-order.md#calls-and-initializers)).
- A struct that declares `Copyable`, or `ImplicitlyCopyable`, is
  rejected when a field cannot be copied so, `uncopyableField`. Where it
  comes among the compiler's errors is in
  [semantics-error-order-types.md](semantics-error-order-types.md#the-order-of-the-type-phase)
  (#164).
- A declaration may not reuse the name of a variable in scope, a
  parameter included, so no variable hides another. Sibling blocks may
  reuse a name. ASAP elaboration relies on this, since it tracks
  variables by name.

### Lists and arrays

The choices for lists and arrays are on
[semantics-lists.md](semantics-lists.md).

### References

The decisions on `ref` bindings and functions that return a reference are
on [semantics-references.md](semantics-references.md).
