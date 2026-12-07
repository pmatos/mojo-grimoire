# Reading and changing list elements

`ListFunctions.v2` is the first widening of the fragment of
[list locals](list-locals.md), under the rules of
[widening a fragment](../lean-model-trust.md#widening-a-fragment). It
covers steps 2 and 3 of #36's plan as one feature: reading and changing
the elements of a list local. `ListFunctions.v2.contains` proves that it
covers every program that `ListFunctions` covers. Its soundness is not
proved yet: it waits for the element-read case in the internal grammar of
the shared proofs, after #34's PR A (#635). Then `ListFunctions` becomes
the alias of `ListFunctions.v2`.

## The fragment

A function of `ListFunctions.v2` may do what one of `ListFunctions` may
do, and also:
- read an element `xs[i]` of one of its list variables, with any index of
  the fragment, wherever a scalar expression goes (`ListFunctions.v2.expr`);
- assign an element, `xs[i] = e`;
- add an element with `xs.append(e)`, and take one out with `xs.pop()` or
  `xs.pop(i)`, as a statement, or as the whole initializer or assigned value
  of a scalar variable (`change`, `pop`);
- assign a whole list a literal, and declare a list variable without a
  value (`literal`, `listDecl`).

It keeps out what later steps of the plan prove:
- an element passed to a `mut` parameter (`noElemMut`), which needs the
  exclusivity rules of list parameters (step 4);
- `pop` as an operand of a larger expression, such as `t + xs.pop()`, where
  a list changes between locating an element and reading it (step 5).

A list variable is otherwise named only as the argument of the standard
library's `len`, as in `ListFunctions`.

The definitions are new, under the name `ListFunctions.v2`, so that no
pinned definition changes until the human approves the switch.

## Tests

`MojoGrimoireTest/Soundness/ListElements.lean` checks 26 programs that
`ListFunctions.v2` newly covers. Each is outside `ListFunctions`, source
syntax, accepted and its own elaboration. Their outputs are the reference
compiler's (1.3.0.dev2026111905). Among them are a list declared with no
value and assigned in both branches of an `if`, and an element used as an
index or a value of the same list. Eight of them stop at an index out of
bounds, after the same output as the compiler:
- past the end, computed negative, constant past the end, and on an empty
  list;
- in an assignment;
- `pop` of an empty list, and `pop(i)` past the end or at a negative index.

It also checks thirteen rejections in the fragment, which the compiler
makes too:
- a negative constant index, in `main`, in a callee and in an assignment
  (`negativeIndex`);
- a `Bool` index (`noMatchingMethod`);
- an uninitialized index, and a list used where it may have no value: before
  any assignment, after an assignment in one branch of an `if` only, and
  after one in a loop (`uninitializedUse`);
- an element of the wrong type passed to `append` or assigned, and a `pop`
  of `Bool`s into an `Int` (`typeMismatch`);
- a literal of `Bool`s assigned to a list of `Int`s (`noMatchingInit`).

The 24 conformance programs that `ListFunctions.v2` covers were run at
eleven fuels, from 0 to 100,000, and none of those runs is stuck.

Three exclusions run, with the compiler's output: an element passed `mut`,
`pop` inside an operand, and `pop` inside the argument of `append`.

Of the 2,562 conformance programs, `ListFunctions` covers 20 and
`ListFunctions.v2` covers 24 (`scripts/fragment_counts.lean`).
