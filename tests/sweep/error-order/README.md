# Feature: which error is reported first

A feature of the rule loop (#1595)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Rule

Step 3 of the loop, fitted to the 1,994 recorded programs of the sweep,
almost all of them rejections; it is the rule of
[semantics-error-order.md](../../../docs/decisions/semantics-error-order.md)
and its three companion pages, put in two sentences:

1. **Phases.** The compiler reports the first error of the first phase
   that has one: the type phase over the whole program, then the flow
   phase, then a missing `main`, then the instantiation phase from
   `main`. Inside each phase it goes declaration by declaration and, in a
   body, in the order of the body, as those pages set out.
2. **Operands first.** Inside a phase, an expression's own errors, of
   its callee, its arguments and its indices, left to right, come before
   the error of the operation that uses it. That includes the verdict
   that an expression gives no reference (`notAReference`), in a `ref`
   binding and where a field, subscript or method needs a place.

Before part 2 was applied to references, 1,909 of the 1,994 agreed; after
it, 1,933, and the conformance suite still agrees on every program
(15,267, with 53 known disagreements). Part 2 fixed the 24 `__NI`
programs of `nested/` and `siblings/`, whose call with no matching
initializer sits under a field access, and the examples of #887,
#1135, #1524 and #1544 as their issues report the compiler's result.
It replaced the checker's special cases for iterator and range calls
and for getter results with one check of the whole expression.

Of the 61 programs that still disagree, these belong to this feature:

- `generated/error_*` (26): the first error of a statement whose
  subscripts call getters that copy their index (#1427). The model
  reports the getter's type error before the compiler's implicit copy,
  or the other way round. This is where part 2 meets the late getters of
  operand order (#1582), and waits for that rule.
- `order11/decl_review_r02`: a type mismatch that the compiler reports
  before a duplicate declaration.

The others are other features' gaps: `generated/run_sweep_*` (28) are
runtime orders of late getters (operand order, #1582);
`literal/literal_deferred_cleanup_wrapped` is a destruction order
(#1592); `iterable/iterable_nested_transfer` a transfer (#1594);
`dlprobe/assign_imm_target_value_UV` a parse gap (#1600); and `p96/a3`,
`b1` and `c6` use a field of a call's value, outside the subset.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were; none is recorded yet. The recorded probes of this feature
are the older folders of the sweep: `pairs/`, `pairs2/`, `nested/`,
`siblings/`, `singles/`, `order6/` to `order12/`, `samecall*/` and the
rest ([the sweep's README](../README.md)).

## Folded issues

- #887, Report a no-match overloaded call bound by ref as noMatchingInit: `i887`
- #942, Type the whole value of None = e before the name: no whole program; its examples are still to be written as probes
- #1031, Report a free function's origin error before a later struct's own errors: no whole program; its examples are still to be written as probes
- #1135, Report an unknown callee in a ref binding as unknown, not notAReference: `i1135`
- #1217, Resolve a repeated free function's error at a call before its declarations: `i1217`
- #1276, Report the fieldwise initializer of a recursive struct before its recursion, as the compiler does: `i1276`
- #1419, Report a missing Comparable order after every type-phase error: `i1419`
- #1420, Report an implicit copy inside a setter's index call: `i1420`
- #1426, Report a late subscript's copy in order inside List[T](…) and Int(…): no whole program; its examples are still to be written as probes
- #1429, Report the compiler's first error beside a one-element literal: no whole program; its examples are still to be written as probes
- #1479, Check a nested assignment index before reporting an unknown field: `i1479`
- #1512, Check the value assigned to an undeclared name before the name: no whole program; its examples are still to be written as probes
- #1515, Check integer lane and nested index errors before an earlier print misfit: `i1515`
- #1524, Check a call on an indexed collection element before rejecting its ref binding: `i1524`
- #1537, Prioritize a missing getter argument over a wrong index type: `i1537`
- #1543, Establish diagnostic priority for mutually dependent getter annotations: no whole program; its examples are still to be written as probes
- #1544, Report a bad argument to a declared function before rejecting its ref binding: `i1544`
