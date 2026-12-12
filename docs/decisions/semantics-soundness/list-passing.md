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
initializers stay intact. `ParamCells.frameOf` gives the frame at body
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
applying `ParamCells.cons`. For one variable repeated in the call,
exclusivity supplies the two reads. For different variables sharing a
root, `ScalarFrame.apart` gives both read-only permissions at once.
Neither could have passed the check for a mutable argument.

A list cell no longer implies ownership. The proofs of element writes,
`append` and both forms of `pop` now take the receiver's permission
to change from the successful `requireMutable` check. The frame then
rules out another non-reference binding at the same root.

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

[The fragment of list locals](list-elements.md) is unchanged. Step 4
still needs calls mixing lists with other types, mutable elements,
temporary list arguments and the effects of a call on the caller's
lists. The shared induction can use `checkListArgument` and
`prepareArg_listRoot` for direct list variables. The binding proof
can use `ScalarFrame.rootBorrow_reads` for two such arguments even
when other arguments intervene. `ArgAt` still excludes mutable lists
and `callFun_mut` still takes signatures without lists.
