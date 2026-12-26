# Current decisions: `type_of` and reflection

This page continues [semantics-compile-time.md](semantics-compile-time.md) with
`type_of(e)` and `reflect[T]` (#1946). The rules and their probes are in
[tests/sweep/type-of](../../tests/sweep/type-of/README.md) and
[tests/sweep/reflection](../../tests/sweep/reflection/README.md).

## Nothing of them is left when the program runs

`MojoGrimoire.Comptime.expand` replaces `type_of(e)` by a type and each
question to `reflect[T]` by a constant. The later chapters of the model see
neither.

`field_ref[i](x)` is the one question that runs. It becomes a call of a function
that takes `x` and returns a reference to its field. So it borrows the whole of
`x`, as the compiler's does, with no rule of its own. A place `x.f` would borrow
the field alone.

## `type_of(e)` is a name until the pass comes to it

The parser cannot know the type of `e`, so it keeps the text, as it does for
`P[n + 1]`. `MojoGrimoire.Comptime.typeOfMeaning` reads it in the scope where it
stands.

`e` has all the errors of an expression that stands there, but it does not run
and is no use. So the pass that checks every declaration also checks a function
of its own that takes the variables of `e` as arguments and holds `e` alone
(`MojoGrimoire.Comptime.errorOf`). Its error is reported for the statement
around. Rejected: `_ = e` before the statement, which would use the variables, so
that a value that was moved away could not be named.

## A literal type is no type of the running program

`type_of(3)` has the one value `3`. A variable of this type becomes a name for
the literal, as a constant is, and is not stored. An assignment to it is checked
and dropped. `type_of(f)` for a function `f` works the same way. A field of such
a type is stored as one of the ordinary type, and an assignment to it is checked
in the same way (`MojoGrimoire.Comptime.literalPlace?`).

A parameter `x: IntLiteral` is an implicit parameter in brackets: each literal that is
passed makes an instance, where `x` is a name for the literal
(`MojoGrimoire.Comptime.LiteralParams`). Rejected: a parameter of the type `Int`, since
`var y: Int8 = x` converts the literal, whatever its size. A parameter of the type of one
literal, `x: type_of(3)`, is outside the subset.

## Functions and calls by their place

`reflect_fn[f]` and its relatives answer with the name of `f` in the source, or with the
name that the linker sees (`MojoGrimoire.Comptime.FunctionNames`). Both are read from the
declaration, not from the instance that the pass made of it.

`call_location()` is the place of the call that runs an `@inline(.always)` function.
Only the text knows it. So `MojoGrimoire.Parse.callerPlaces` gives such a function two
parameters more, the line and the column, and writes them at each call before the file
is parsed. Rejected: a stack of places while the program runs, which every rule of a
call would have to carry. A call does not tell which of the functions with its name it
runs, so all of them take the two parameters, and so do all initializers of a struct.

An operator has no arguments to write the place in, and its method takes one operand. So
`MojoGrimoire.Parse.operatorPlaces` declares the method twice. The copy takes the place. The
operator's first operand carries it, in a call of a function that gives the operand back, until inference
knows that the operator calls the method; then it calls the copy instead. What still calls the
first method has no place that can be read, so the program stops as outside the subset. This
costs nothing in a file that does not import `call_location`. Rejected: a place in
each expression, which every pass would carry for this one question. The other
methods that the language calls itself, such as that of a sign, stay outside the subset.

The path of the file depends on the machine;
`?` stands for it, as in the error of an assert.

## Known and unknown answers

Where a declaration is checked for all values of its parameters, an answer about
a type parameter is an unknown value (`MojoGrimoire.Comptime.symbolFor`), and the
type of its field an archetype with no bounds. The number of fields and what
they conform to are known in each instance. Names and `is_struct()` never are, so
they prove no claim.

## Traits of types that hold values

`conforms_to(Optional[X], Copyable)` is the question `conforms_to(X, Copyable)`.
`MojoGrimoire.Comptime.traitParts` says this for lists, arrays, tuples and
`Optional`, for each trait. The table was compared with the compiler's on 28
types and 18 traits, with no difference.

`String` is `ImplicitlyCopyable`. So a generic function bounded by that trait
takes one, and may now fit beside another function. The choice between
functions with parameters in brackets follows the rule for all overloads of
[variadic-overloads](../../tests/sweep/variadic-overloads/README.md)
(`MojoGrimoire.Comptime.chosenRival`).

## Members of library types

`List[Int].T` keeps its text until the pass reads the type before the point
(`MojoGrimoire.Comptime.appliedLibrary`), as `P[3].k` does for a struct of the
program. `List[T]._PointerType` is the type `Pointer[T, MutUntrackedOrigin]`
(`MojoGrimoire.Core.elementPointer`, #1224), and `_InteriorOrigin` a value that can only
be discarded. The probes are in `tests/sweep/list-members/pointer_type_1.cases.json` and
`tests/sweep/associated-types/applied_members_*.cases.json`.

## What waits

Each program that waits is in the folder's `behind.json` with the issue of what it waits for.

- `call_location()` in an initializer that the
  language itself may call: one that copies, converts or makes a default value (`cq_ctor_*`).
- The place of a call through a function value (`cp_as_value`): it differs between
  the optimization levels.
- The fields of the types of the library.
- The name of the type of a view, of a list or of a text (`nm_span`, `nm_std`).
- The type of a closure (`ta_closure_ty`), and the type of a literal in a declaration of
  other kinds than a plain parameter (`lt_*`).
