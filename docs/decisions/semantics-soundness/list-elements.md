# Reading and changing list elements

`ListFunctions.v2` is the first widening of the fragment of
[list locals](list-locals.md), under the rules of
[widening a fragment](../lean-model-trust.md#widening-a-fragment). It
covers steps 2 and 3 of #36's plan as one feature: reading and changing
the elements of a list local. `ListFunctions.v2.contains` proved, before
the switch, that it covers every program that the approved `ListFunctions`
covered. The widening is done: `ListFunctions` is now the alias
`def ListFunctions : Program → Prop := ListFunctions.v2`, the first
version is `ListFunctions.v1`, and `ListFunctions.v2.contains` holds of
the alias by definition. `ListFunctions.v1.included` keeps the inclusion
of the first version in `ListFunctions`, proved as before statement by
statement against the first version's definitions, which stay pinned and
unchanged.

## Soundness

Theorem `soundListFunctionsV2` proves `SoundOnSource ListFunctions.v2`
(`Soundness/ListFunctionsV2.lean`): every accepted source program of the
fragment, after one elaboration, finishes, runs out of fuel or stack, or
stops at an index out of bounds, at every fuel. `ListFunctions.v2.ops`
proves that the fragment is contained in `OpFunctions`, the internal
grammar of the shared proof, which has the reads
([element reads in the shared proof](list-locals.md#element-reads-in-the-shared-proof))
and the changes
([changes to list locals in the shared proof](list-locals.md#changes-to-list-locals-in-the-shared-proof)):
the assignment of an element, `append`, `pop`, the assignment of a whole
list and a list declared without a value. `runOpFunctions` then gives the
theorem. The inclusion is proved expression
by expression and statement by statement, against the fragment's own
grammar, so the shared grammar may grow without changing the fragment.
The fragment binds no reference, so the inclusion uses the shared
grammar with no reference names; `refNamesBlock_of_op` shows that such a
body declares none, as for `ListFunctions.v1` and `StructFunctions`.

The theorem is pinned with its statement. #895, which changed only the
manifest, added the alias's statement to `ListFunctions`; the Lean PR
after it made the switch and dropped the old statement
([widening a fragment](../lean-model-trust.md#widening-a-fragment)).
`soundListFunctions : SoundOnSource ListFunctions` is now
`soundListFunctionsV2`, in `Soundness/ListFunctionsV2.lean`, and keeps
its pinned statement.

## The fragment

A function of `ListFunctions.v2` may do what one of `ListFunctions.v1`
may do, and also:
- read an element `xs[i]` of one of its list variables, with any index of
  the fragment, wherever a scalar expression goes (`ListFunctions.v2.expr`);
- use a scalar expression as a statement, and assign an element, `xs[i] = e`;
- add an element with an `xs.append(e)` statement (`change`);
- take one out with `xs.pop()` or `xs.pop(i)`, as a statement or as the
  whole initializer or assigned value of a scalar variable (`pop`);
- assign a whole list a literal, and declare a list variable without a
  value (`literal`, `listDecl`).

It keeps out what later steps of the plan prove:
- an element passed to a `mut` parameter (`noElemMut`), which needs the
  exclusivity rules of list parameters (step 4);
- every other use of `pop`, including as an operand, argument, condition
  or return value (step 5).

A list variable is otherwise named only as the argument of the standard
library's `len`, as in `ListFunctions.v1`.

The fragment classifies core programs. An augmented assignment into a
list element currently has the same core syntax as an assignment with
that element read again in its right-hand side. With an effectful index,
the model can evaluate the index twice. The single evaluation of an
augmented assignment's index is tracked in #198.

The definitions are new, under the name `ListFunctions.v2`, so that no
pinned definition changed before the human approved the switch. The
definitions of the first version, such as `listFun` and `listStmt`, stay
pinned and unchanged: `ScalarFunctions.lists` shows that every program
of scalar functions is one of `ListFunctions.v1`, and
`ListFunctions.v1.ops` that every program of the first version is one of
`OpFunctions`, which `soundScalarFunctions` and `soundScalarMain` use.

## Tests

`MojoGrimoireTest/Soundness/ListElements.lean` checks 27 programs that
`ListFunctions.v2` newly covers. Each is outside `ListFunctions.v1`, source
syntax, accepted and its own elaboration. Their outputs are the reference
compiler's, on the nightly 1.3.0.dev2026111905. Among them are a list declared with no
value and assigned in both branches of an `if`, an element used as an
index or a value of the same list, and a scalar expression statement with
a call that updates a variable. Eight of them stop at an index out of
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

On the conformance suite at main `43eaa695`, the first version covered 20
of the 2,573 programs and `ListFunctions.v2` covered 26
(`scripts/fragment_counts.lean`). Each of the 26 was unchanged by
elaboration and could run at eleven fuels, from 0 to 100,000, without
getting stuck. At main `b58acdad`, with the switch, `ListFunctions`, and
so `ListFunctions.v2`, covers 52 of the 3,861 programs, and
`ListFunctions.v1` 44 (`scripts/fragment_counts.lean`); #895 gave 42 and
50 at `e1d736f9`, and the two added since are
`basics/semicolons_blocks.mojo` and `basics/semicolons_functions.mojo`,
which both versions cover.

Three exclusions run, with the compiler's output: an element passed `mut`,
`pop` inside an operand, and `pop` inside the argument of `append`.
