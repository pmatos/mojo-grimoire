# Current decisions: semantics, pointers

This page says how the model represents `Pointer` (#1822). The rule itself is in
[`tests/sweep/pointers/README.md`](../../tests/sweep/pointers/README.md) and
[`tests/sweep/origins/README.md`](../../tests/sweep/origins/README.md): a
pointer is a `ref` that is kept in a value. Raw addresses are on
[semantics-memory.md](semantics-memory.md).

## The type of a pointer holds its origin

A pointer has the type of a view, `Ty.listIter`, with a traversal of its own,
`ListTraversal.pointer kind origin`. The origin is a set of places
(`MojoGrimoire.Core.Origin`). So a check that needs the targets of a pointer
reads them from the type of the variable that holds it, and the check needs no
record of what the variable was last assigned. That is how Mojo behaves: a
pointer declared with a wider origin keeps all of it alive.

- `Pointer(to=p)` is the method `$pointer` of the place `p`, and `p[]` the
  method `__getitem__` of the pointer. No constructor of the syntax is new, so
  no pinned statement changes.
- An origin that a caller gives, by `Pointer[T, _]` or `[o: Origin]`, is a
  variable that no program can name (`openRoot`). The function's body then
  needs no second kind of origin.
- A call puts the origins of its arguments in its result type
  (`MojoGrimoire.Check.Signature.settled`). Inference, the checks and the
  destruction of values all ask one function for the type of a pointer,
  `exprTyAt`, each with what it knows of the variables in scope.

Rejected: a struct type with a pointer field. No check of the model would see
its origin.

## A struct with origin parameters

A value of `struct V[o: Origin]` has its origins in its type too. They are a part
of the type's name (`MojoGrimoire.Core.heldName`): `Ty.struct` holds the name `V`
with a text for each origin. So `Ty` has no new constructor, and every
function that compares two types compares the origins. A function that looks up
the struct takes the name apart (`heldStruct`).

The struct can have a destructor, unlike a pointer. So a variable that holds one
has a slot of its own, and what it points to is kept under a second name
(`MojoGrimoire.Elab.heldAlias`).

Rejected: a list of arguments in `Ty.struct`. It would change about 290 places,
nearly all of which have no use for it.

## An origin beside a type or a value

In `struct V[T: Copyable, o: Origin]` the two kinds of parameter go different
ways. A type or a value chooses a copy of the struct, as compile-time code does
([semantics-compile-time.md](semantics-compile-time.md)): `V__v1` for `Int`. An origin is
no part of the choice, and stays in the name of the type after the copy's:
`V__v1` with `origin_of(a)`. So neither pass has to know the parameters of the other, and two
values that differ only in what they point to share their methods.

Rejected: a copy for each origin. An origin names variables of the caller, which
the copy cannot see, and a value may point to `a` or `b`.

## A view in a field

The type of a view has no origin in the model: a variable that holds a view is an
alias of what it shows. A field `Span[T, Self.o]` needs one. So it has a type of its
own, `ListTraversal.held kind origin`, which every check reads as a pointer to a view
(`MojoGrimoire.Check.pointerTy?`). The rules of pointers for conversion, validity,
exclusive use and destruction then hold with no second version.

Inference adds two hidden methods where the types meet: `$hold` makes the type with
an origin from a view, and `$shown` reads it as a view. Both keep the value. No
other part of the model sees the type.

Rejected: an origin in the type of every view. The checks of views work on aliases,
and all of them would change for a case that only fields need.

## A type argument that names an origin

For `T` in `f[T: Copyable](x: T) -> T` a call may give `Pointer[Int, origin_of(a)]`, a type that names a
variable of the caller. The copy of `f` for this type gets an origin parameter in
the place of the origin, `Pointer[Int, T_origin0]`, and `Box[T]` gets `Self.T_origin0`
(`MojoGrimoire.Comptime.closedTy`). The rules for origin parameters then say what a call may do and what its result
points into, and one copy serves every variable.

Only the pass for compile-time code makes such copies. A program with type
parameters that mentions pointers or views goes through that pass (`MojoGrimoire.Parse.passesOrigins`). The
others keep the older way: with the pass on for all of them, 31 recorded programs changed.

Rejected: a copy for each origin. The copy would name variables that are not in
its scope, and a recursive call could need copies without end.

## Pointers in tuples and optional values

The type of a tuple is a struct whose name is the text of its elements' types. That text cannot
hold an origin: a struct would name variables of one function. So the library's struct has an
origin parameter for each origin, `Tuple[Pointer[Int, Self.held0], Int]`, and the type of a
value has the origins after the name, as that of any struct with origin parameters
(`MojoGrimoire.Check.holdingTy`). The rules for such structs then hold for tuples and
optional values with no more code. A view in one is a view with a named origin, as in a field.

Pointers to memory that no variable holds keep their text, since it says all.
Dictionaries and the other collections do not have such parameters yet.

An empty optional value of such a type names places that it does not point to. A use of it uses them all
the same, as Mojo does, but making it does not (`MojoGrimoire.Elab.makesEmpty`).

## The variable of a loop

The variable of `for ref x in xs` is a reference to the place `xs[i]`, so that all reads
and writes work as for any reference. Mojo gives it the origin of `xs` as a
whole. The model keeps both: the reference points to the element, and the shapes that decide
which references a change invalidates are those of `xs`
(`MojoGrimoire.Check.refShapes`), as is the origin in the type of a pointer to `x`
(`MojoGrimoire.Check.placeAt`).

## What a call may change through a pointer

A call that is given a pointer ends the references to the elements of the list that the pointer may
change, whatever its body does. The check reads the places from the argument's type and records each as
changed (`MojoGrimoire.Check.reachedBy`), as it does for a place that is passed `mut`. So references,
operands that were located before, and pointers follow the rules for changes that exist.

Which operations count is a list, `MojoGrimoire.Check.looksOnly`: Mojo's library decides it, operation by
operation, and no property that a program can see explains it. Implicit copies and moves follow a rule, by whether the
type is copied bit by bit and passes in registers (`copyCalls`, `moveCalls`).

Rejected: to look at what the callee does. Mojo rejects the later use of the reference
even when the callee does nothing.

## The value of a pointer

A pointer holds a `PointerTarget`: a `place`, which is a location of the store,
or an `address`, a number that the address book of
[semantics-memory.md](semantics-memory.md) leads to a location. `pointee` is the one function
that turns a target into a location.

## A value that a returned pointer points to

The pointer that `f(T(1))` returns may point to the temporary, which lives until
the last use of the pointer. The model puts such an argument in a hidden
variable before the statement (`MojoGrimoire.Parse.PointerTemps`), as it does
for the value of a conditional. Then the rules for variables give its lifetime.

## A value with a pointer at its last use

A call that takes such a value for the last time gets the value itself, while what the pointer leads to
lives until the call is done, since the callee may read it. The elaboration therefore keeps two times
apart: the value dies with the operands (`givenLast`), the target with the operation. Rejected: one time for both,
which copied the value and destroyed the original after the call.

## Outside the subset

A pointer with an origin of any value keeps every variable in scope alive at
each use. The model has no such use, so it marks a function that has both the
pointer and a value whose destruction shows (`TyEnv.pointersOutside`). The other
gaps are in Appendix A.

A conversion that fails between two origins, to a pointer that only reads, is
`unprovenConstraint` of `__init__`: Mojo's message is that of a claim that
nothing shows to hold ([conformance-classes-comptime.md](conformance-classes-comptime.md)).
