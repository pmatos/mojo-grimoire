# Borrowing a list and its elements

The first proof of step 4 of #36 establishes the exclusivity condition
for borrowing a list variable or passing one of its elements `mut`.
`Check.listArgumentsApart` proves that if two arguments borrow the same
list variable, they must both be reads. The result uses the locations
of the actual call and the success of its exclusivity check. It applies
in either argument order, with any intervening arguments.
`checkExprAs_listArgumentsApart` obtains this condition directly from
the success of a call expression with a resolved signature, using the
variables in scope before checking any argument.

## Which arguments count

`Check.ListBorrow` covers a variable `xs` of type `List[T]` that is not
an alias bound with `ref`. It counts `xs` passed to a `read` or `mut`
parameter of type `List[T]` and `xs[i]` passed to a `mut` parameter of
type `T`. An `Int` or `Bool` element passed by value does not count.

`ListBorrow.location` gives the single location contributed by each
borrow. Its shape has the root `xs` and either no steps or one list
step, regardless of the index. `locationArgs_selected` shows that the
locations of selected arguments occur in order among those of the
whole call, even if the arguments repeat. `checkExclusive_list` then
rules out the same root for any two such locations when one is passed
`mut`.

## Checking list variables against a signature

`checkListArgument` covers a variable passed to a `read` or `mut`
parameter of type `List[Int]` or `List[Bool]`. The variable must be
outside the reference names. The caller's `LocalVars` then supplies
`ScalarAccess`. The check finds the variable, matches its declared
type to the parameter and requires permission to change it for `mut`.
`CheckedListArg` records initialization only under `Strict s`, on a
reachable path in the flow phase.

`checkListArguments` uses `ScalarCheck.checkedArguments` for any number
of such arguments. For a successful call with a resolved signature,
including a declared `len`, `checkExprAs_listArguments` recovers both
the argument check and exclusivity. `checkedListCall` applies that
exclusivity result to the whole-list borrows. Argument checks alone
give no guarantee that a variable passed twice is passed only for reading.

## Preparing and binding a list variable

For a `read` parameter, `prepareArg_readList` locates an initialized
list variable and passes its whole cell. The variable can itself be
a read-only parameter. `ArgAt` requires a caller binding at that root
with the same declared type as the parameter. Checking the elements
alone could not distinguish an empty list of integers from one of
booleans. A later scalar overwrite keeps the list (`ArgAt.overwrite`).

`bindParams_scalar` now binds those arguments alongside scalars and
borrowed structs. Its `ParamCells` permits repeated read-only borrows.
`ParamValue` uses `LocalValue` for scalar lists and keeps `WholeValue`
for scalars and structs, so the existing rules for struct fields and
initializers stay intact. `ParamCellsAt.frameOf` gives the frame at body
entry for ordinary conventions, with structs restricted to reads.
Cleanup skips borrowed lists and keeps their values complete
(`CleanupBindings.borrowed`).

For a call entirely on list variables, `bindCheckedListBorrows`
starts with a successful call check in reachable flow and a matching
frame. It composes `evalArgs`, `loadArgs` and `bindParams`, allowing
the fuel for binding to differ from that for evaluation. At body entry,
the store is unchanged and `ParamCells` holds for all parameters,
including mutable ones. `bindCheckedListReads` is the read-only case.

`evalArgs_listBorrows` replaces the read-only induction. It uses
`ScalarFrame.lookupList` and `prepareArg_listRoot` to locate the
argument, then `bindParams_listRoot` to bind its parameter after
binding the rest. It keeps the caller variable for each binding so
that `ScalarFrame.rootBorrow_reads` can justify each overlap when
applying `ParamCellsAt.cons`. For one variable repeated in the call,
exclusivity supplies the two reads. For different variables sharing a
root, `ScalarFrameAt.apart` gives both read-only permissions at once.
Neither could have passed the check for a mutable argument.

A list cell no longer implies ownership. The proofs of element writes,
`append` and both forms of `pop` now take the receiver's permission
to change from the successful `requireMutable` check. The frame then
rules out another non-reference binding at the same root.

## Preparing a mutable element

`checkListElementArgument` covers an element of a direct list variable
passed to a mutable parameter. The index check supplies a scalar typing
derivation for an integer. The argument check supplies the matching
element type, permission to change the list and the place recorded for
the late read. `CheckedListElement` requires initialization only in
reachable flow. Its `apart` theorem uses the enclosing call's
exclusivity check to exclude every other direct borrow of that list
variable, including those before the mutable element.

`prepareArg_listElement` covers both steps of the first argument in
`argsOrder`. It uses `elemRefAt` to locate the element. The index can
call functions that overwrite scalars, so the proof retains
`Overwrites` and passes on the resulting machine. The pending argument
is a place at the caller's root followed by a single element step.
`partAt` there gives a scalar of the parameter's type. The test for
an integer subscript looks at the base type. A list of integers
therefore needs no temporary. Passing an element of an integer with
write-back is step 8 (#709).

## Borrowing a list literal

In an ordinary call to a function taking a list for reading, `[1, 2]`,
`List[Int]()` and `[]` all reach the same typed literal form. The last
two have no elements. The corresponding boolean forms work too.
`checkArg_readListLiteral` exposes the successful argument check.
`checkListTemporary` uses the element case of the argument induction
to type each expression. It compares the list type even for an empty
literal. The premise for each element avoids requiring `OpFunctions`
for the whole program. That requirement would exclude the callee
because it takes a list parameter.

`prepareArg_listTemporary_order` gives the exact order of evaluation.
`prepareArg_listTemporary` leaves a pending literal with one scalar
operand per element. A place stays a location. A call in a later
element or argument may overwrite a scalar before it is read.
`listTemporary_rank` puts these literals in the ordinary argument pass.
`loadArg_listTemporary` uses `readScalarLiteral`, shared with direct
evaluation of a literal, at the store reached in that pass. The result
names one fresh cell containing the narrowed list. These are the
single-argument cases for the mixed argument proof in step 4.

## Keeping a pending element valid

A scalar element can be pending even when it makes no borrow for
exclusivity. In `combine(xs[1], shrink(xs))`, the first argument
locates the element before the second argument runs. Its value is
read afterwards. Passing the list to a nested call by `mut` invalidates
the pending location. This is the [interior reference rule](../semantics-references-invalidation.md),
independent of D-0017.

For the mixed argument induction of step 4, `checkExprAs_listRecheck`
recovers the successful `checkArgs` run and the recheck of its actual
locations. The state here is the one after the arguments and before
the enclosing call records its own changes. `checkArgs_listElement`
splits this run around any direct element passed to a `read` or `mut`
parameter. The split gives the checks of the prefix, the element and
the suffix, including the state at each boundary.

The mark is the change count after the element's own index has run.
In reachable flow, for a list variable that is not an alias at recheck,
`recheckLocs_listElement` rules out a whole-list change among the
records since that mark. It allows a change to an element, a change to
another list and earlier changes to this list. The argument induction
still needs to relate recorded changes to writes in the store.

## Tests and scope

`MojoGrimoireTest/Check/ListPassing.lean` applies the theorem to a mutable
element and its list separated by a copied integer. It also checks
source programs. Two reads of the same list, a single mutable element,
a copied integer beside a mutable element and mutable arguments on
different lists run with the pinned compiler's output. Two mutable
elements of one list clash even at different indices.

The model rejects a mutable element beside its list passed `read` under
[D-0017](../../conformance/decision-log-d0017.md). With either order of
the arguments, the pinned compiler accepts the call. After the callee
increments `xs[0]` from 10 to 11 through the element, the callee's read
through the list prints 10 at the default optimization level and 11 at
`-O0`.

`MojoGrimoireTest/Soundness/ListBinding.lean` applies the binding
and frame results to the same list passed twice, verifies forwarding a
read-only parameter, and rules out borrowing an empty `List[Bool]` as
`List[Int]`. The source tests and the pinned compiler agree on two
reads of the same populated or empty list and on the subsequent append
by its owner. Both reject the empty-list type mismatch and attempts
to assign an element or append through a read-only parameter.

The same tests now apply the call result to a read-only parameter
passed twice to a declared `len` and exclude a repeated variable when
one parameter is mutable. The forwarded call prints 30 in both the
model and pinned compiler. Both reject an uninitialized list. Direct
argument checks also cover the type phase and unreachable flow, which
allow a blank variable.

A further example applies the result to a mutable parameter and a
read-only parameter together. In a source program, two read-only
parameters that share a cell are forwarded under distinct names,
with a mutable borrow of an empty list between them. The program
prints `10 20` in the model and pinned compiler. Both reject a repeated
root passed mutably alongside reads, including through a `ref` alias,
and a mutable destination that is uninitialized or an empty list of the
wrong type. The `ref` case tests the language's rejection rule. The
binding theorem covers direct variables only.

`MojoGrimoireTest/Soundness/ListElementBorrow.lean` applies the argument,
exclusivity and preparation results. The model and pinned compiler
both print `1`, `2`, then `2 10 22 30 False` when the index increments
a counter and the next argument increments it again. The call changes
the element at the first index. A second call changes a boolean in
place. With a one-element list the first call stops after `1`, before
the second argument. Both reject an uninitialized list, a read-only
list and a boolean element passed to a mutable integer parameter.
Direct checks contrast a blank list in reachable flow with the type
phase and unreachable flow. The tests also inspect the pending argument
from `evalArgs` and exhaustion of fuel during its preparation.

`MojoGrimoireTest/Soundness/ListTemporary.lean` applies the checks,
preparation and loading to a read-only argument. It inspects the store
before and after loading two literals and on exhaustion of fuel.
Both the model and pinned compiler give lengths 2, 0 and 0 for each
element type. With `x` initially 1 and `bump` incrementing and returning
it, `inspect([x, bump(x)], bump(x), [x, bump(x)])` prints 2, 3 and 4
in sequence, then `4 2 3 4 4`, with 4 left in `x`. Both reject
`[True]` and `List[Bool]()` for `List[Int]` and a list literal for a
mutable parameter.

`MojoGrimoireTest/Check/ListRecheck.lean` applies the split to the
middle argument of a call. It checks the mark boundary, unreachable
flow and the type phase. With `xs = [3, 5]` and `shrink` removing
and returning the last element, both the model and pinned compiler
reject `combine(xs[1], shrink(xs))`. With whole lists instead,
`combine(xs, shrink(xs), xs)` prints `1 5 1` for the two lengths and
the removed element between them. Both also reject a mutable element
followed by a nested change of its list, even inside a sum. A change
of the list before locating the mutable element and of a different list
afterwards is accepted. With `bump` incrementing and returning a mutable
integer, `combine(xs[1], bump(xs[1]))` prints `6 6` in both. The
element remains valid and the first argument reads the updated value.

[The fragment of list locals](list-elements.md) is unchanged. Step 4
still needs calls mixing lists with other types, binding mutable elements,
binding and cleanup of list temporaries and the effects of a call on
the caller's lists. The shared induction can use `checkListArgument` and
`prepareArg_listRoot` for direct list variables. The binding proof
can use `ScalarFrame.rootBorrow_reads` for two such arguments even
when other arguments intervene. `ArgAt` still excludes mutable lists
and `callFun_mut` still takes signatures without lists.
