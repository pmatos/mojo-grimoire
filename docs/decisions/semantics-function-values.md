# Current decisions: functions as values

This page continues [semantics.md](semantics.md) with how the model reads
a function of the program used as a value: its type, the call of a value,
the conversions between function types and what stays outside the subset.
The human ruled on 2026-12-10 that the model supports functions as values
now (#418), which lifts the exit 3 of 2026-11-30 (#197, #409).
ADR-2026-12-10-1833 records the design. Each verdict below is the pinned
compiler's.

## Types

- A function type is `def(P, …) thin [raises] -> T`, with `thin` and
  `raises` in either order and `-> None` when there is no `->`
  (`Ty.fn`). Each parameter has an optional name, a convention (`read`,
  which is unwritten, `mut` or `var`) and a type. A type without `thin` is
  the trait of closures. The model reads it, nested functions, capture
  lists and `lambda`, and puts a program with one outside the subset until
  they run (#937).
- In a function type, the name and the colon can both be absent.
  A colon alone still leaves the parameter unnamed. An unnamed
  parameter after a named one gives `invalidType` before name resolution
  in that annotation, including in a struct field (#1409). In a
  signature this precedes name resolution in any input or result. Each nested
  function type starts a new parameter list. A convention
  takes precedence even before a colon, so `def(mut: Int) thin` and
  `def(mut Int) thin` have the same mutable parameter. To name a
  read parameter `mut`, write `def(imm mut: Int) thin`. To take a
  struct called `mut`, write `def(imm mut) thin`. The printer keeps
  `imm` in both cases and before `imm`, `out`, `deinit` or `read` in
  the same position (#418, #1165).
- The type of the function `f` (`funTy`) is its parameters, without the
  `out` one, with their names, its result, which an `out` parameter gives,
  and whether it raises. `var g = f` gives `g` that type.
- A function value is passed by value and copied implicitly: the compiler
  passes it in registers. `g^` of a variable of function type is the place
  `g`, whose transfer has no effect, as for an `Int` (#131).
- Any value of a function type converts to a type that differs from its
  own only in the names of its own parameters (`fnConverts`). A function
  type inside a parameter or the result keeps its names: a value of type
  `def(f: def(x: Int) thin -> Int) thin -> Int` does not convert to
  `def(def(Int) thin -> Int) thin -> Int`, "TODO: function type
  conversions between closures not supported yet", `typeMismatch`, on
  both nightlies (#1398), whatever the call: into an initializer or a
  literal too, not `noMatchingInit`. The compiler fails so only once
  it has chosen a candidate, so the error comes as an implicit copy
  does, after every other argument's misfit (`lateFnConversion`,
  `copyTier`): `Ops(h, True)` is `noMatchingInit`. In the index of a
  subscript that is read late, `q[h]` where `q`'s struct declares both a
  getter and a setter, the error waits longer, as the copy of an index
  does: `use(q[h], nope)`, `q[h] + nope` and `q[h] = nope` report `nope`
  first (`lateCheck`, `checkSetter`). Each function type has its own
  parameter names. A repeated name there is `duplicate`.
- A function's name converts further (`nameConverts`, `valueAt`, `funRefAt`): a
  `read` parameter may become `mut` or `var`, and a function that does not
  raise may become a raising type. Results must have the same shape. It
  converts wherever it meets an expected type: an initializer, an
  assignment, a value argument, a returned value and an element of a list
  literal whose type is known. A literal with no type expected takes the
  type of its first element (Known gaps).
  Rejected: the same conversion for any value. The compiler rejects it for
  a variable, a call's result or an element, with "TODO: function type
  conversions between closures not supported yet". The human ruled
  `typeMismatch` on 2026-12-11. The programs `error_type_mismatch_*` of
  the suite's `generated/` record it. Adding `raises` or changing a read
  parameter to `mut` or `var` on a function value fails after candidate
  selection, like nested renaming (#1413). This includes a place bound
  to a `mut` or `ref` parameter, where instantiation fails. A separate
  argument that does not fit still rules out the candidate first.
  Narrowing a convention or removing `raises` rules it out directly
  (`functions/widen_*`).
- A place copied into a `var` parameter converts as any value of its
  type does, by parameter names (`fnConverts`), also into explicit
  initializers, list methods and list and array literal elements. The
  nightly 1.3.0.dev2026111905 required the exact function type there,
  outside a synthesized fieldwise initializer, with "cannot pass ... in
  call argument" or "cannot implicitly convert ... in 'ref' argument"
  (#932). The nightly 1.4.0.dev2026121305 converts it (#1398).
- Overload resolution considers every function type to which the name
  could convert, even for a variable. On 1.4, adding `raises` costs one
  implicit conversion per argument, before convention mismatches break
  ties. Renaming parameters at any depth and changing a read parameter
  to `mut` or `var` cost nothing (#1414, `argConversions`,
  `functions/rank_*`). The argument itself must still convert after
  selection. For example, a stored value can win without adding
  `raises` and then fail on nested parameter names. A literal element
  also has to convert after selection.
- A place passed `mut` or `ref`, or a call's reference passed so, is
  bound, not converted: its type may
  differ from the parameter's in the names of parameters of functions in
  it, at any depth, as both nightlies run it even when the callee calls
  or replaces the value (`expectBound`, `sameShape`, #1398). On the
  1.4 pin this includes lists, arrays and nested lists, also inside a
  function's parameters, for a direct place or a returned reference
  (#1411, `functions/bind_*`). Array lengths must agree. Conversion
  still requires exact collection element types, names included.
  A `read` place converts as a value does. A `mut` or `ref` place converts no
  further, since the callee may store a function of the wider type into
  it. The compiler
  accepts such a call when the callee never uses the parameter, and fails
  its instantiation when the callee calls it. The human ruled
  `typeMismatch` for the conversion on 2026-12-11 (#932).

## Calls

A call through a raising function type needs a handler or a raising
caller, like a direct call (#974). Naming the function alone is allowed.

- `g(…)` where `g` is a variable, a parameter or a field of function type,
  and any call whose callee is not a name, such as `xs[i](…)` or
  `pick(b)(…)`, is the call of a value (`Expr.callValue`). `(f)(…)` is
  `f(…)`. The callee is the call's first operand, passed by value to a
  `read` parameter of its type: an expression, such as `pick(b)`, is
  evaluated before the arguments, and a place is read after them, so
  `g(change(g))` calls the function that `change` stores in `g`, and
  `fs[0](change(fs))` is `invalidatedReference`. The arguments are matched
  against the parameters of the callee's type, by the rules of an
  ordinary call; a callee whose type is no function type is
  `missingMethod` of `__call__`, and a struct with `__call__` keeps its
  own dispatch.
- The call passes its arguments as the callee's type says, then calls the
  function. Where a conversion has turned a `read` parameter into a `var`
  one, the call destroys the argument once the callee returns, the last
  such argument first.
  Rejected: passing the arguments as the function's own declaration says,
  looked up at run time, since a converted `read` parameter would then
  be passed by reference and its argument never destroyed, which the
  pin does destroy.
- A function referenced as a value is instantiated: its body is checked as
  if it were called (`instCall`). The walk from `main` visits only
  [reachable statements](semantics-instantiation.md), including
  temporary arguments of a computed callee and the discarded result
  of an indirect call. A conversion that takes ownership on behalf of
  a borrowing function instantiates the argument's destructor
  (`instConversion`, `functions/fn_inst_*`). The pin disagrees across
  optimization levels when the function value is unused and such an
  instantiation fails. The human ruled on 2026-12-20 that the model keeps
  rejecting the program, as `-O0` does (#1184, D-0014).

## Indirect call diagnostics

An `invalid indirect call` reports the same class as a direct call
with the same problem (#418). Missing or extra arguments give
`arityMismatch`. A mutable argument that cannot be changed gives
`immutablePlace`. A conversion that fails gives `typeMismatch`,
as does a failed conversion in assignment or an ambiguous merge
of two function types that convert to each other.

A call through a value also obeys the [rules for building a result in
place](semantics-references.md). The function type supplies the parameter
conventions and result type. If the result needs a destination, a
mutable argument may not change a list containing that destination.
A transfer to a consuming parameter also counts as a change here, so
`cs[0] = h(cs^)` fails when `h` takes the list by value and constructs
the result in place (#1272, `functions/indirect_destination_*`).
Conversely, an argument may not borrow an element of a list the
destination holds. An exclusivity violation between two arguments or between an
argument and the result gives `argumentExclusivity`. The diagnostic
ends in "in call" with no function name. An unnamed parameter appears
as an empty quoted name.

## Comparisons with function operands

When a struct supplies a comparison that takes a function, selection
uses the same function conversions as a named call. This applies in
both directions, including a reflected call that places the function
on the left. The two inputs swap places for a reflected call. An `out`
result stays in its declared position and gives the type of the
expression. In a literal such as `[f]` or `[g(1)]`, resolve the function
or the indirect call before testing the literal against each candidate.

The nonraising comparison supplied by a trait is distinct from any
raising overload. A method with identical inputs and result that declares
`raises` cannot implement the trait. The default still applies in that
case, even from a raising caller. A raising `__lt__` does not satisfy
`Comparable`. A differently shaped raising overload remains callable.
The rule on #974 applies to the selected declaration. The cases under
`tests/conformance/functions/comparison_*.mojo` exercise these choices
on the pinned compiler (#418, #194).

## Misuse

A function value has no operator, no `__bool__`, no attribute, no
subscript and no `Writable` conformance: `g == g`, `g + 1`, `not g`,
`if g:` and `g and True` are `missingMethod`, `g.x` is `unknownAttribute`,
`g[0]` is `notAList` and `print(g)` is `notPrintable`, as in the compiler.
`ref r = f` is `escapingReference`, as the function has no memory origin.
A value passed where an `Int` is expected, `xs[f]`, `len(f)`, `P(f)` or
`List[Int](f)`, fits no overload: `noMatchingMethod` for the subscript,
`noMatchingInit` for the others. The diagnostics of a call of a value,
"invalid indirect call: …", have the classes of the same errors of a
direct call (`tests/conformance/diagnostics.json`).

## Functions with a `ref` parameter

Such a function has a hidden parameter in brackets, the origin of the argument. So has one
whose `Span[T, _]` or `Pointer[T, _]` leaves open whether what it is given may change.
So it is a value at compile time only, and `arityMismatch` or `typeMismatch` in
the running program (#934,
[the rule](../../tests/sweep/function-references/README.md)). Its type has
`ref` before the parameter, and no variable, field or parameter that a program
declares may have that type. A constant or an argument in brackets stays the name
of the function, and a call of it is a call of the function. One of several
functions of a name gets a copy under a name of its own, so that the call does
not choose again. An argument of a
type parameter with a function type as its bound becomes, in the instance, a
value of the struct that stands for the type
([semantics-variadics.md](semantics-variadics.md#such-a-function-as-a-value)),
whose `__call__` has the `ref` parameter. A method `S.m` at compile time is a
function that calls the method.

## Still outside the subset

These uses remain outside the subset.

- A transfer `f^` or subscript `f[…]` of a function's name. On 2026-12-11
  the human ruled `notAPlace` and `arityMismatch` respectively (#932).
- A field or a method of a function's name, `f.x`, `f.x = e`, `f.m()` or
  `f.copy()`, which the compiler reports as `unknownAttribute`: the root
  of a place is a variable (#933).
- `List[T](…)` of a function type `T`, with arguments, whose elements Mojo
  gives a type other than `T`. The human ruled this a compiler bug on
  2026-12-11. The modelled copy and its decision log are tracked by #969.

Closures, functions inside functions and function types that are not `thin`
have [a page of their own](semantics-closures.md).

A method used as a value, `S.m`, is in the model since #2051
(`tests/sweep/explicit-destruction/README.md`), and one of a library type
since #1036 (`tests/sweep/prelude-members/README.md`). A call of a
value takes keywords by the names of its function type
([keyword arguments](semantics-keyword-arguments.md)).

## A list of functions

A list literal of function values with no type expected merges the types of
its elements from the left, two at a time: the result is the type that the
other converts to. So `[inc, boom]`, with `boom` raising, has `boom`'s type,
and `[inc, neg]`, whose types differ only in their parameter names, is
`typeMismatch`, for each converts to the other (#936). Then each element
converts to the merged type.
