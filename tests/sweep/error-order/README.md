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

Thirteen points follow from the two, each found with the probes below:

- **An assignment to a name.** `z = e`, where nothing declares `z`, and `None = e`
  report the errors of `e` first, those of the implicit copies inside it too. A
  place alone, as in `None = c`, is not copied before the name is rejected. Every
  other name that can't change, such as `len`, `Int` or a function, is
  `immutablePlace` at once, and so is an augmented assignment (#942, #1512).
- **An origin.** The origins that a free function names are resolved with its
  signature, so their errors come before those of a method of any struct, but
  after those of the fields and initializers of a struct above the function
  (#1031). A name in an origin that is no parameter is `escapingReference` when
  something declares it, and `unknownVariable` otherwise (#440).
- **A number of arguments.** A getter that takes two indices and is given one is
  `arityMismatch` after the index's own error and before its misfit (#1537).
- **A member after an index.** In `xs[i].bad[0] = 9` the errors of `i` come before
  that of `bad` (#1479).
- **What `print` takes.** The own errors of every argument come before that of one
  that can't be printed, also those in the index of a number, `print(n, r[zz])`
  (#1515).

- **An operand that does not fit.** The misfit of an operand comes before the copy that
  it would need. A struct on the right of a number's operator is a misfit before the left
  side is copied. `**` has several methods, so its misfit is `noMatchingMethod`, and
  that of `**=` is `typeMismatch` (`operand_*`).
- **A literal in a constructor.** The elements of an inner literal in `List[Int]([[zz]])`
  are typed before the literal is found not to fit (`i1429_*`, `operand_b*`).
- **A literal that is an operand.** A literal that `not`, `-`, `~`, `and` or `or` takes, or
  that is a test, is built, its copies included, before the operator looks for its method:
  `not [m]` is the copy of `m` (`literal_operand_*`).
- **A literal in an index.** The own errors of its elements come first, but an array builds the
  literal before it asks whether a call in it may raise, and matches it last
  (`literal_index_*`). A place in an index has ordered its own errors already
  ([the order](../../../docs/decisions/semantics-error-order-place.md#a-literal-as-an-index)).
- **A type in a getter's signature.** A type in brackets after the name of a parameter,
  as in `def __getitem__(self, List: B) -> List[1]`, needs the getter of that
  parameter's type. Two getters that need each other are `recursiveStruct`
  (`i1543_*`, `getter_*`).
- **Fixed names set together.** In `f, x = 1, 2` the values come first, then the
  names from left to right. In `None /= e` the errors of `e` come first (`fixed_*`).
- **A name declared again.** In `var f = e`, where the block has a variable, a constant, a
  parameter or a function `f` already, the errors that finding the type of `e` meets come
  first: an unknown name, a misfit, `var f = max`, which is `ambiguousCall`. Then comes
  `duplicate`, and only then what keeping the value needs: its conversion to a written
  type, the use of a variable without a value, and a method without a call, as in
  `var f = s.upper` (`again_*`).
- **A subscript that may not raise.** A subscript `s[1]` that is an operand calls its
  getter with the operation that takes it. Where nothing may raise and the getter raises,
  `raisingCall` therefore comes after the errors of the later operands and of the
  operation, as in `two(s[1], zz)`, `print(s[1], zz)` and `s[1] + zz`. The getter is called
  at once, and its error comes first, in a t-string, as the operand of `-`, `~` or `not`, on
  either side of `and` or `or`, and as the index of a list. Any other call that raises is an
  error in its turn (`late*`).

Before part 2 was applied to references, 1,909 of the 1,994 agreed; after
it, 1,933, and the conformance suite still agrees on every program
(15,267, with 53 known disagreements). Part 2 fixed the 24 `__NI`
programs of `nested/` and `siblings/`, whose call with no matching
initializer sits under a field access, and the examples of #887,
#1135, #1524 and #1544 as their issues report the compiler's result.
It replaced the checker's special cases for iterator and range calls
and for getter results with one check of the whole expression.

## Probes

The `iNNNN.mojo` programs are the examples of the folded issues, copied as
they were. The cases files hold 285 more, written for the issues that had no whole
program and for the first five points above: `assigned` and `operands` have one setup each,
and `whole_*` are whole programs. The other recorded probes of this feature
are the older folders of the sweep: `pairs/`, `pairs2/`, `nested/`,
`siblings/`, `singles/`, `order6/` to `order12/`, `samecall*/` and the
rest ([the sweep's README](../README.md)).

Later probes, 218 more, fitted the points about operands, literals and names set
together: `operand_*`, `order_*`, `getter_*` and `fixed_*`.

`random_pairs` is a check of the finished rule on programs that it was not made from: 600
random programs, each with two errors, of which 54 are kept here. The model named the
compiler's error in 599. The other one, `r126`, led to the 48 `again_*` probes and the
point about a name declared again; all 600 agree since. The 159 `late*` probes fitted the last point.

## Status

Steps 1 to 5 of the loop are done. The model agrees with 1083 of the 1096 probes here and
with all but four of the `generated/error_*` programs. The others wait for another
feature, whose issue is beside each in the `behind.json`:

- three `i1429_*`, two `operand_*` and four `generated/error_implicit_copy_*`: a function
  where a value of another function type is expected, which the compiler rejects late (#937);
- `getter_a2` and `getter_a8`: a value that is no constant in the brackets of the type of a
  getter, beside a parameter named `List` (#1329);
- `late3_b2` and `late4_a2` to `late4_a5`: two errors in a t-string, and `late3_e9`, a text sought
  in a list of numbers (#1329).

## Folded issues

- #887, Report a no-match overloaded call bound by ref as noMatchingInit: `i887`
- #942, Type the whole value of None = e before the name: `i942_*`, `assign_*`
- #1031, Report a free function's origin error before a later struct's own errors: `i1031_*`, `origin_*`
- #1135, Report an unknown callee in a ref binding as unknown, not notAReference: `i1135`
- #1217, Resolve a repeated free function's error at a call before its declarations: `i1217`
- #1276, Report the fieldwise initializer of a recursive struct before its recursion, as the compiler does: `i1276`
- #1419, Report a missing Comparable order after every type-phase error: `i1419`
- #1420, Report an implicit copy inside a setter's index call: `i1420`
- #1426, Report a late subscript's copy in order inside List[T](…) and Int(…): `i1426_*`
- #1429, Report the compiler's first error beside a one-element literal: `i1429_*`
- #1479, Check a nested assignment index before reporting an unknown field: `i1479`
- #1512, Check the value assigned to an undeclared name before the name: `i1512_*`, `assign_*`
- #1515, Check integer lane and nested index errors before an earlier print misfit: `i1515`
- #1524, Check a call on an indexed collection element before rejecting its ref binding: `i1524`
- #1537, Prioritize a missing getter argument over a wrong index type: `i1537`
- #1543, Establish diagnostic priority for mutually dependent getter annotations: `i1543_*`
- #1544, Report a bad argument to a declared function before rejecting its ref binding: `i1544`
