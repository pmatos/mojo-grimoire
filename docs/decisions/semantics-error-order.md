# Current decisions: semantics, the order of errors

This page continues [semantics.md](semantics.md) with the order in which
the model reports the errors of a program that it rejects. The suite
compares a rejection's first error, so the model must find the errors in
the compiler's order. Each part of #96 edits this page as it changes that
order.

## The compiler's tiers

The pinned compiler reports a program's errors in three tiers, probed on
the nightly 1.3.0.dev2026111905 for #96 and recorded again for each pin:

1. "failed to parse": type errors, overload resolution included. The
   bodies of the free functions and `main`'s signature come first, in
   declaration order, then each struct in declaration order.
2. "failed to run the pass manager": a missing return anywhere in the
   program comes first, and the pass stops there. Then each function in
   declaration order, struct methods among the free functions: its uses of
   values, invalidations, errors at exit and partial destructions, before
   the next function's. A missing `main` comes after every error of this
   tier.
3. "function instantiation failed": a literal of `Int`s of the wrong
   length, a constant index out of range of an array, and a negative
   constant index of a `List`. From `main`, at the default level, `-O3`,
   a function's own errors come first, in text order, then its callees,
   the last call first, depth first. At `-O0` the order of two such
   errors can differ, and it is left undefined
   ([below](#when-the-optimization-level-changes-the-order)).

The human ruled on 2026-11-20 that the checker follows this order, by
checking a type phase, then a flow phase, then an instantiation phase over
the whole program (#96, option (A)), and on 2026-11-22 that each tier
keeps the compiler's own order inside it, as the probes show. The plan of
#96 lands it in parts (ADR-2026-11-21-1941).

Rejected: a local fix per construct (option (B)), since each needs another
deferral such as `lateElemTy`; and text order inside each tier, which
disagrees with the probes.

## The checker's phases

`MojoGrimoire.Check.checkProgram` reports the first error of the first
phase that finds one (#96 parts 4 and 7). Type and flow check every
body. Instantiation follows only the calls from `main`, including those
that destroy values (#264). Each phase skips checks of other phases where
they reject (`flowCheck`, `instCheck`):

- the flow checks: a use of an uninitialized value or of a part moved out,
  a reference that a change invalidated, a part destroyed while it is
  built from its fields, what a function leaves at a `return` or its
  end, and what a loop's body leaves for the next iteration. The type
  phase finds where a body can reach its end without returning its
  result, and the flow phase reports that missing return first;
- the instantiation checks, which the instantiation phase runs after the
  flow phase (Part 7, below): a literal of `Int`s of the wrong length,
  which in the other phases gives the type that its place expects, and a
  constant index that is negative or beyond an array's or an `Int`'s last
  element;
- a missing `main`, which comes after the flow phase. `main`'s
  signature and the fields of copyable structs are checked in the type
  phase.

So in the type phase every variable is whole and no reference is
invalidated.

A comparison whose left operand is a literal that holds an inner literal
of another length where an `Int` is expected converts it as the compiler
does ([semantics-comparisons.md](semantics-comparisons.md)): every phase
types it with the other operand's type, and its constraint fails when the
call is instantiated.

The suite's area `order/` holds the pairs of the ruling's matrix across
two tiers that the model parses (`order/pairs/`, `order/pairs2/`), the
other probes that the phases fixed, and one program for each difference
below that Part 4 removed, recorded from the pin.

Reporting type errors first also reports, before a flow or an
instantiation error, the model's own wrong type-tier rejections and the
errors that it orders wrongly inside the tier. Each such program that
Part 4 changed is listed on its PR with the open issue of its rejection,
as [process.md](process.md#one-issue-several-prs) allows.

Inside a phase, an operand's errors come first
([operands first](semantics-error-order-place.md#operands-first)).

## The order of the flow phase

Flow checks apply only on
[reachable paths](semantics-loop-exits.md#reachable-flow-paths) within
each declared body (#265). This includes missing returns and loop exits
outside loops.

The flow phase follows the order of the compiler's pass manager (#96
part 5, `checkFlow`), probed on the pin:

1. A missing return, anywhere in the program, in the order of the
   declarations, comes before every other flow error. The type phase finds
   it as it checks the body, and the flow phase reports it.
2. Then each function in the order of the declarations in the source, the
   members of a struct interleaved with the free functions, and in a
   struct its members in their order: a function's errors all come before
   the next function's.
3. Inside a function, its uses of values and what it leaves at a
   `return` or its end come in the order of the body, and a value that
   may not end, `partiallyDestroyed`, comes after them all (#159). The
   model checks a body once through every stage (`Stage`), and, only
   when that finds a value that may not end, once more without it.

The plan of #96 put the errors at a return after every use. The pin
reports an exit error at an early `return` before a use after it
(`order/flow_use_after_exit`), so the two share a stage. The suite's
`order/flow_*` and `order/missing_return_*` programs hold the pairs of
each rule.

A missing `main` comes after the flow phase, and before the
instantiation phase.

## The order of the instantiation phase

The instantiation phase follows the compiler's instantiation of the
functions from `main` (#96 part 7, `MojoGrimoire.Check.checkInst`),
probed on the pin at the default level, `-O3` (`order/inst_*`,
`tests/sweep/order7/`):

1. In a body, its own errors come first, in the order of the body: a
   literal of `Int`s of the wrong length, and a constant index out of an
   array's or an `Int`'s range, negative or past its last element. An
   index of an `Int` other than 0 is D-0009's, and takes the array's rule.
2. Then its calls, the last first, each instantiated depth first, once:
   free functions, methods, initializers, operator methods, getters and
   setters, and a destructor where the value is destroyed, after its last
   use, as elaboration places it. A value destroyed inside an expression
   is destroyed after its statement. The destructor is the one that the
   struct declares, or else the one that the compiler synthesizes, which
   destroys the fields, the last first; a list's or an array's destroys its
   elements. In `f(g())`, `f` is the last call. A negative constant index
   of a `List` fails as a call does.

[Reachable code](semantics-instantiation.md) describes which calls
instantiate a body, including unnamed values' destructors (#264).

The arguments of `range` in `List[u](range(…))` follow the same order
(#339): among a body's own errors, a constant index out of an array's or
an `Int`'s range comes in the order of the arguments, before a literal of
`Int`s of the wrong length, and both come before the calls, so before a
negative constant index of a `List`, which fails as a call, the last one
first. The flow errors of every argument come before them, as in any
expression.

A condition's missing `__bool__` follows its own type errors and
precedes a read or copy of its value (#195).

### When the optimization level changes the order

When a body holds two errors of the instantiation phase, or one and a
call of a function that holds another, the compiler
can report a different one first at `-O0` than at `-O3`, the default
(#324, #331). The human ruled on 2026-11-26 that this is not a compiler
bug: the order between two such errors is left undefined, and either
level's order is acceptable
([the ruling](https://github.com/pmatos/mojo-grimoire/issues/331#issuecomment-7190045721)).
The two levels order them so, as probed on the pin:

- At `-O0`, a literal of `Int`s of the wrong length comes first in its
  body. A constant index into an array is ordered as a call: the last
  call in the body comes first, so of two such indices the later one is
  reported, and an error inside a function that the body calls after an
  index comes before that index.
- At `-O3`, a constant index into an array comes in the order of the
  text with the body's literals, before the body's calls. In the
  arguments of `range`, the index comes before the literal whichever of
  the two is written first.
- At both levels, a negative constant index of a `List` is ordered as a
  call.

The model follows `-O3` in a body and in the arguments of `range`, where
it reports a constant index into an array before a literal of `Int`s of
the wrong length whichever of the two is written first (#339). No suite
program pins an order that differs at `-O0`: `record` refuses a program
whose first error differs
at `-O0` ([conformance.md](conformance.md#optimization-levels)), so the
six programs of #324 and the `range` probes of #339 whose order differs
between the levels stay unrecorded in `tests/sweep/order7/`.

Rejected: a compiler bug whose fix reports `-O0`'s order at every level,
since its last call first is hard to defend as the fixed compiler's
order; and deferring the question to #96's instantiation phase, since #96
is closed.

At `-O1` and above the pin drops the right operand of `or` when a
variable that holds `True` is on its left, and with it a literal of
`Int`s of the wrong length inside it, which only `-O0` rejects. The
human ruled this a compiler bug on 2026-11-26 (#324,
[D-0014](../conformance/decision-log.md)): the fixed compiler rejects
it at every level, and so does the model (`noMatchingInit`). The same
holds under a variable that holds `False` on the left of `and`
and in an `if` branch. After a literal `True` on the left of `or` or
`False` on the left of `and` the pin runs the program at every level, and so
does the model (#346).

## The order of the type phase

The [type phase](semantics-error-order-types.md) follows the order of
the compiler's first pass (#96 part 6). [Struct resolution](semantics-error-order-structs.md)
determines when one declaration resolves another and when a cycle of
arrays is rejected (#358).

## The order inside a call

Inside a call, the compiler reports a call's errors in this order (#96
part 9, #89), probed on the pin (`order/call_*`):

1. The callee: an unknown function or method comes first.
2. Each argument's own expression, in full, left to right: an unknown
   name, an operator's misfit, a transfer with no origin of its own, and
   every error of a call nested in it, its implicit copies included. A
   literal's own expressions are its elements; converting it to the
   parameter's type is part of the match.
3. The number of arguments.
4. Each argument's type and mutability, left to right, the receiver of a
   method first: a value of the wrong type, a receiver or a place passed
   `mut` that may not change. It is that error even when its type does
   not fit (#884); a mutable one of the wrong type, and the
   element of an `Int`, are the type's misfit (#222).
5. The implicit copies of the arguments, and of the value that a call
   returns a reference to. A literal passed to a `Bool` whose elements
   initialize one, `f([1, 2])`, is `noMatchingInit`, in this tier too
   (#883).
6. The exclusivity of the arguments passed by reference.

The checker checks a call's arguments in one pass, and puts its errors in
that order where they meet (`callOrder`, `checkArgs`, #335). A wrong number
of arguments comes once their own expressions are typed (`ownArgs`). Each
argument's own expression is checked once, as the checker reaches it, and
an error inside it comes at once. The argument's match with its parameter,
its type, mutability and copy, waits when it fails in the type phase
(`deferMatch`): the own expressions of the arguments after it are typed
first, an error of the tier of copies (`copyTier`) is matched again
without copies, and when it still is, the arguments after it are matched
without copies, so that a later misfit comes first
(`misfitRest`). An error of a later phase comes
at once. A call that returns a reference, passed as a value, is checked by
reference once, and the copy of its result is part of its match
(`copiesRef`). So a failing argument is checked once at each level, and a
chain of failing nested calls costs its depth. Exclusivity is checked after
the arguments. This holds for calls, methods, initializers and the
operators' methods.

The elements of a literal keep the order of
[the order inside declarations and literals](#the-order-inside-declarations-and-literals),
which types them again after a failure, but not for an error that this
would only find again (`CheckError.settled`, #335). So each element is
checked once at each level too.

A literal used as an index keeps the same order (`indexOrder`): the own
errors of its elements come first, whatever the place's type, so
`l[[True, nope]]` is `unknownVariable` (`order/index_literal_own_*`).

A call of a program's own overloaded name that no declaration fits, or
that two fit equally well, fails after every argument's own expression
is typed, in the place of step 3: `noMatchingInit` or `noMatchingMethod`
(#417), and `ambiguousCall` (#761). So `f(g(1, 2))` is `g`'s
`arityMismatch`, and `f(a + 1) + nope` and `[f(a + 1), nope]` are
`ambiguousCall`, as on the pin (`overloads/ambiguous_*`). An ambiguous
call bound by `ref r = f(…)` or returned as a reference is `ambiguousCall`
too, not `notAReference` (`overloads/ambiguous_ref_*`).

## The order inside a place

The order in which a place is typed, from its variable outward, and the
errors of its subscripts, are on their own page,
[semantics-error-order-place.md](semantics-error-order-place.md).

## The order inside declarations and literals

A declaration's initializer is typed before its name is found to be
declared already (#96 part 11, #134), probed on the pin
(`order/decl_*`): `var s = s.nope` is `unknownAttribute` where `s`
exists, and so is `ref s = s.nope`. The initializer's own expression
comes first: a literal with no type expected in full, since its elements
give its type, `var s = [1, True]` a `typeMismatch`, and a call by
reference. A literal is built with the declared type before the duplicate:
`var s: List[Int] = [True]` is `noMatchingInit`, but `var s: Int = [1, 2]`
is the redefinition, since that literal fails only when it is
instantiated. A value's other conversion to a declared type comes after
the duplicate: `var s: Int = True` is the redefinition. A declared type
that names no declaration comes before both, `unknownVariable` (#237,
`rejected/unknown_type_before_initializer`,
`rejected/unknown_type_before_duplicate`).

A value's type comes before its implicit copy, as in a call: the value
of a declaration, an assignment and a `return`, and an element of a
literal. `var b: Int = xs`, with `xs` a `List[Int]`, is `typeMismatch`,
and `var a: List[Int] = [xs]` `noMatchingInit`; `var a: List[Int] = xs`
alone is `implicitCopy` (`order/decl_copy_*`). An assignment to a place
that may not change is reported before the value's own errors, as #174
found for its type: `x = zz`, with `x` a `read` parameter, is
`immutablePlace` (`order/decl_assign_*`).

Inside a literal with no type expected, the compiler reports, in this
order (#133, `order/decl_lit_*`, `order/decl_empty_*`):

1. The own expressions of all its elements, at any depth: an unknown
   name, an operator's misfit, a call's misfit or arity. `[[], zz]` is
   `unknownVariable`, and `[[], [1 + True]]` `noMatchingMethod`.
2. Its elements built in order: an empty literal, which has no type, and
   an inner literal with elements, with its own misfits and copies.
   `[[], [1, True]]` is the empty literal, `[[1, True], []]` a
   `typeMismatch`, and `[[xs], [1]]` `implicitCopy`.
3. The literal's own misfit, then the copies of its places: `[xs, [1]]`
   is `typeMismatch`.

A literal that initializes a type that is not a list or an array, or an
`Int` with a length other than 1, types only its elements' own
expressions before its misfit: `var q: Int = [[xs]]` is `noMatchingInit`,
and `var q: Int = [xs, zz]` `unknownVariable`. A literal passed to `len`
is an array of its first element's type, to which its other elements
are converted, so `len([xs, [1]])` is
`implicitCopy`, and its misfits are `noMatchingInit`: `len([xs, True])`
(#341).

The checker types the initializer first when the duplicate name is found
(`valueOwn`, `typedFirst`). A literal's check that fails in the type
phase types its elements' own expressions first (`ownArgs`), then builds
its inner literals in order (`literalElems`). When a value's check
reports an implicit copy, it checks the value again without copies
(`copyLast`), and a misfit comes first. The compiler's
"invalid redefinition of 'V'" is `duplicate`.

Inside a comparison, the compiler converts a literal operand to the type
of the other operand, and that conversion decides the order of its copies
and misfits. The model follows it for a literal that holds a place that
cannot be copied implicitly
([semantics-comparisons.md](semantics-comparisons.md), #338), also beside
`List[u]()`, whose type converts the literal: a conversion that fails as
a whole, or the method's constraint, comes before the literal's elements
are built, and its copies come as they are (`tests/sweep/cmp338/`).

## The order inside an operator

The model finds a missing method from the operands' types before it
reads them, once it has typed them, as the compiler does: an error
inside an operand comes first (`s + nope` is `unknownVariable`), and an
uninitialized operand after (`var s: S; s + 1` is `missingMethod`). A
struct, list or array operand is never copied first.

`and` and `or` differ: the left operand's conversion with `__bool__`
comes before every error of the right operand, an unknown name included
(#357, `order/logic_left_*`). Errors inside the left operand still come
first. When both operands have the same struct type, the copy of the
left operand into the result comes after both operands' own errors and
the left operand's test, unless a `var` or `deinit` `self` takes it
first, wherever the operation stands, in a subscript's index too:
`lT[pz(t1 or t2)]`, with a `mut self` `__bool__` and `t1` a `read`
parameter, is `immutablePlace` (#362, `order/logic_own_*`). The copy
that a `var` or `deinit` `self` takes comes first in an index too: with
`T(Copyable)` and `__bool__(var self) -> Int`, `lT[pz((t1 and t2))].n`
is `implicitCopy` (#356, `order/logic_own_*_self_copy_index`).
[semantics-operators.md](semantics-operators.md) gives the rule.

## Where the model differs today

The checker's phases follow the compiler's tiers, and each phase its
order across the declarations, statements and expressions. The model
still differs from the compiler in the comparisons of the next section.

## Comparisons not yet ordered

The comparisons whose literal operand holds a place that cannot be
copied implicitly and whose order the model does not yet follow, such
as a literal converted to an `Int` or a `Bool`, or one compared with
`List[u]()`, and the other comparisons not yet modelled, stay on their
page, [semantics-comparisons.md](semantics-comparisons.md), with their
order tracked on #338. No bridge to `main`'s order remains: Part 4c of
#96 removed the last two, for the struct tests of #191 and the
comparisons of part 2 of #166 (#281).

Where `notInLoop` falls in this order is on
[semantics-loop-exits.md](semantics-loop-exits.md#break-and-continue-outside-a-loop).
