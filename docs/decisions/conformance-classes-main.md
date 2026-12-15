# Current decisions: conformance, the entry point

This page continues [the error classes](conformance-classes.md) with the
compiler messages of a program's `main`.

A program with no free function `main`, such as one of structs alone or
one whose `main` is a method, is "module does not contain a 'main'
function". The human ruled on 2026-12-10 that `diagnostics.json` maps it
to `noMain`, matched whole by `^module does not contain a 'main'
function$` (#319); the rejected alternative was a new class. The pattern
writes `'main'` out rather than a name slot, which the check that a
message quoting a name reaches a pattern with a name slot (#271) accepts
since the human's ruling of 2026-12-10 (#844, #868,
[the suite](conformance.md#the-suite)). The suite's
`rejected/no_main_*` programs record the message, and the errors of the
bodies that come before it. The compiler reports it
after the errors of the bodies' types, names and flow, and before a
constant index out of bounds, as the model does
([the order of errors](semantics-error-order.md)).

The specification reports one class, `noMain`, for a `main` of any shape
but no parameters and no result. "'main()' does not accept arguments;
remove them" maps to `noMain`, with a name slot for `'main()'`, since the
check of quoted names accepts only words spelled out (#1399). On the 1.4
nightly it is the first error of `order/type_359_main_list_param_resolves`,
which needs a class. "'main()' does not return a value; remove the return
type" maps to `noMain` the same way. The compiler
checks the shape of the first `main` before a redefinition: after a
`main()` of no parameters and no result, a second `main` of one signature
is "redefinition of function 'main' with identical signature", and one
that differs only in its result "redefinition of function 'main', cannot
overload on return type", both `duplicate`
([redeclaration diagnostics](conformance-classes-redefinitions.md)); a
first `main` of another shape gives its shape error, `noMain` in the
model. A second `main` with parameters after `main()` gives its shape
error too, `noMain`: the compiler checks a second `main` where the first
stands, its signature first, and reports a redefinition only for one
that takes nothing but `out` parameters (#852).
