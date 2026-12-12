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

[The fragment of list locals](list-elements.md) is unchanged. The next
proofs of step 4 need to connect this condition to the caller's cells
when binding parameters, allow a mutable parameter at a list element
and account for the changes a call can make to a list. A list literal
or empty list constructor used as an argument needs its own value case.
