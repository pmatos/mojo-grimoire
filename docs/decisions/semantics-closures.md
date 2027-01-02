# Current decisions: closures and functions inside functions

This page continues [semantics.md](semantics.md) with a `def` inside a
function, its capture list, `lambda`, and function types that are not `thin`
(#937). The rule and its probes are in
[tests/sweep/closures](../../tests/sweep/closures/README.md) and
[closures-types](../../tests/sweep/closures-types/README.md).

## Closures are replaced before the checks

The rule says that a closure is a struct with a field for each `var` capture,
and that a call passes it each variable that it refers to. So the core language
has no closures. The pass that replaces
[compile-time code](semantics-compile-time.md) replaces them too, and the
checks, elaboration and the interpreter see only structs, functions and calls:

- A plain nested `def` is a function `f__cN` of the program.
- A closure is a struct `closure__cN`. Its fields are the `var` captures, its
  initializer copies or moves them in, and its `__call__` runs the body.
- Each variable that the closure refers to is one more parameter of `__call__`,
  which every call passes by name. Which variable it is is known from the type
  of the closure, since each `def` has a type of its own. A function that takes a
  closure has these parameters too, and is copied once for each closure type
  (`MojoGrimoire.Comptime.Hidden`).
- A statement `_ = x` after the statement that uses a closure keeps `x` alive
  where no call passes it (`keeping`).
- The origin of a result, `-> ref[x] T`, names the parameter that takes `x`. Where
  the closure does not refer to `x`, it names one more parameter that the body
  cannot reach, so that each `return` is checked by the ordinary rule
  (`MojoGrimoire.Comptime.ResultOrigins`).
- `f.x` of a variable that `f` refers to is a value of a struct with no members
  (`heldReference`).

So the rules of aliasing, lifetimes and references of the closure's variables are
those of ordinary arguments, with nothing added to the checks.

Rejected: a value that holds references, as the views of lists have it. It would
have needed the origins of a reference in the type of every struct, list and
function that a closure passes through. A closure needs less, because its type
already names the variables. Values that hold any reference wait for pointers and
origins (#1822).

## Where errors are found

Every body is checked where its `def` stands, called or not. The pass puts a
copy of the function around it, up to the `def`, before the body, so that the
errors before it come first. Uninitialized values and missing returns come after
all other errors, first in the closures (`lateOrder`). A move of a variable
through a reference is found between the two (`State.moves`).

An error of a closure is reported in the declaration `closure__cN.body`, and one
of a plain nested function in `f__cN`.

The classes of these errors are in
[conformance-classes-closures.md](conformance-classes-closures.md).

## Function types as traits

`def(Int) -> Int` is a trait whose name is its text, with the one method
`__call__`. The program gets such a trait when a type names it
(`MojoGrimoire.Comptime.FunctionTraits`).

A call through such a bound takes the names, the markers and the default values of
the bound. The copy of a generic function for one closure knows the closure's
own `__call__` only, so each call there is written for its parameters
(`ownArgs`). A plain function given for `F` gets a type with the names of
the bound instead (`asBound`). Two parameters may stand for one closure in a copy, `app(c, c)`,
though their bounds differ. So the checks of the generic function tell which parameter each call goes through
(`noteCalled`), and the copy asks for that (`calledAt?`).

Each function inside another has a number (`withClosureNumbers`), as each condition has. What the checks of a
generic declaration tell of a closure is kept by it, since two closures may have one name and one body.

## Closures that change what they hold

`self` of a closure's `__call__` stays a `read` parameter, since a call borrows the
closure read, but the body may change it (`Param.isCalledClosure`): the checks give
it the access of a `mut` one and the elaborator keeps what the body puts in it.
Whether the change lasts to the next call needs no rule of its own. A closure held in registers is declared
register-passable (`heldInRegisters`), and the interpreter passes such a
`read` argument as a copy of its bits; any other closure is the caller's place. At
compile time all closures are in memory (`closuresInMemory`).

The rule is that of the pinned compiler at `-O0`
([lambda-forms-changes](../../tests/sweep/lambda-forms-changes/README.md), #2504), as the human
ruled on 2026-12-30, at compile time too. Its optimizer loses some of these changes and may read
freed memory, so the ruling is provisional until Modular answers
([record](../conformance/compiler-bugs/issue-937-changed-capture.json)).

## `lambda` with parameters in brackets, and as a default value

- A `lambda` with brackets is a closure whose `__call__` has them. As a constant it is a
  function of the program (`lambdaConstant?`).
- A `lambda` that leaves out types gets them written into its head before anything reads it:
  a default value from the declaration (`withDefaultLambdas`, once per program), an argument from the
  callee (`withLambdas`), a variable or a constant from its type (`lambdaFor`).
- A default `lambda` of a parameter whose type is a parameter `F` tells the call what `F`
  is (`inferDefaults`).

## Function types with parameters in brackets

- Such a type is `Ty.struct` of its text, `def[n: Int](Int) thin -> Int where n > 0`
  (`isOpenFunction`), since `Ty.fn` has no place for the parameters. The names around it that it uses are
  added to the key after a line break, `with T = Int` (`openType`), which no text of a program holds. `State.openTypes` holds what each says.
- One that is not `thin` becomes a trait of the program with a generic `__call__`, and a function given
  for it becomes a closure that holds nothing (`openValue?`), so calls, inference and
  copies are those of closures with brackets.
- A parameter `f` in brackets of a `thin` one is a `Meaning.family`: the function given,
  or, where the declaration is checked for all values, a function that has only a head
  (`declareTyped`).
- An argument of an open type, `def(Some[K])`, is rewritten to a parameter with no name, `def[](Some[K])`,
  before the pass (`withOpenForms`), so fitting has one form to compare (`fitsOpen`).
- An origin in the brackets of a function type is read as the `_` that means the same (`withOpenOrigins`), since
  `CtParam` has no place for an origin. Where its order matters, the type is outside the subset (`originsComeFirst`).
- A call follows the names, the defaults and the markers of the type, not those of the function
  (`throughType`). A function with parameters keeps the type that it was declared with among its given values
  (`typedAs`, `HeldAs`), so the type goes where the function goes: into a struct, under a new name, and through brackets
  (`appliedAs`).
- Which bound the call of a value follows is known by the declarations that its expression uses (`calledKey`,
  `Scope.declared`), not by its text: two variables may have one name.
- Where several declarations can give a `lambda` its types, the other arguments choose by the rule of overloads
  (`chosenTyped`).
- What the other arguments of a call tell comes before an argument that is a `lambda` or such a function
  is read (`toldBy`): the bound may name it, as `T` in `F: def[n: Int](T) -> None`.
- Whether a closure over a `T` is held in registers is decided once, in the checks of the generic
  declaration, by the claims known where each variable is declared (`Scope.factsOf?`), and kept by the number of the closure.

## Left open

What still differs is in the status of the probes' README and in Appendix A.
