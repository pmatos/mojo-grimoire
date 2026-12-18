# Feature: operand order

The first feature taken through the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers the order in which one operation, such as a call, a method call,
an operator, `print`, a construction or an assignment, evaluates, moves,
copies and reads its operands. Destruction then follows the rule of
another feature: a value dies right after the last step that uses it.

## Rule

The recorded probes confirm these steps. The first hypothesis came from the
results quoted in #1131, #1134, #1254, #1452, #1463, #1532, #1533, #1538 to
#1541, #1550, #1569, #1574 and #1577. It put the copies before the literals,
and the late getters after both. `b_two_LN_VC`, `d_literal_copy_between_ref_getters`
and `d_copy_from_ref_getter_then_literal` show that these are one step.

1. **Evaluate.** Every nested call that is not a late getter runs, depth
   first, and so does every index of a place. Each gives a value or a
   reference. An index is evaluated once, also in an augmented assignment.
   An index into an `Int` is not part of this step: it is an argument of the
   store, which reads it after the value.
2. **Load.** In operand order, from the right for a reflected operator:
   - an operand that a `var` parameter or a struct field takes by copy is
     copied,
   - a literal is built from its elements, which it loads one by one by this
     same rule,
   - a subscript of a struct that declares both `__getitem__` and
     `__setitem__` calls its getter.
3. **Read.** In the same order, plain places are read, and the references
   that calls and getters returned. In a literal, only the references that
   its getters returned wait for this step, until the other elements are
   loaded.
4. **Move.** The transfers, as `x^`, take their values. So `f(t1^, t1)` copies
   `t1` before it moves it (`b_one_VM_VC`).
5. **Run.** The operation runs. Operands that it takes by reference are in use
   until it is done.

A value dies at the last step that uses it. What several loads use dies at the
last of them. The sources of earlier copies die before the next literal or
getter takes its own operands.

## Probes

Each program prints what it does, so the order of its lines shows the
order of the steps.

- `a_CTX_X_Y`: two operands, one that changes a counter `k` and one that
  reads it. `CTX` is a free call (`call`), `print`, a `@fieldwise_init`
  construction (`init`) or `+` (`op`). Kinds: `P` reads `k`, `L1` is
  `[k]`, `L2` is `[k, 0]`, `RR` is a call that returns a reference to
  `k`, `C` is a call that changes `k` (`bump(k)`), `G` is a late getter
  that changes `k` (`r[k]`).
- `b_two_X_Y`: two operands over two values, `t1` and `t2`, whose
  destructors print. Kinds: `VC` copies into a `var` parameter, `VM`
  moves into one, `RD` borrows, `FD` reads a field, `LN` is a literal
  of a field, `GT` is a late getter indexed by a field, `CT` is a call
  that reads the value. The order of `del` lines shows when each value's
  last use happened.
- `b_one_X_Y`: the same, with one value in both operands.
- `c_set_I_V` and `c_add_I_V`: `xs[I] = V` and `xs[I] += V`, with an
  index and a value that read or change `k`.
- `d_*`: programs that the reviews of #1538 and #1540 found, on which `main`
  and the compiler differed.
- `e_ref_getters_CTX`: two subscripts of one struct whose getter changes it
  and returns a reference into it, as the operands of a call (`call`), a
  method call (`method`), `print`, a `@fieldwise_init` construction
  (`init`), a literal (`literal`) and a chain of operators (`chain`). The
  rule says that both getters run before either reference is read, as
  #1550 showed for an operator.

## Status

Every probe is recorded. The rule above explains each result of the
`a_`, `b_`, `c_`, `d_` and `e_` probes but one, and the model follows it
on 168 of the 177 probes. Since #1582's first change, the model destroys
what a literal's elements before a getter last use before that getter
runs, so the `d_literal_*` probes, `d_two_literals_first_with_ref_getter`,
`d_getter_in_literal_index` and `i1131` agree. Nine probes disagree:

- `d_print_int_index_then_call`: the compiler reads the index into an
  `Int` after the next operand of `print` has run. The rule does not
  cover such an index outside an assignment yet.
- `i1452`: a literal `[k]` of one `Int` is built in its turn, before a
  later getter changes `k`. The model reads it as it reads `k`, after
  the getters.
- `i1539`: a literal that a returned reference points into is built when
  its call loads its operands, after a nested call has changed `k`. The
  model builds it first.
- `i1541`: a literal that reads `c`, then a move of `c` in the index of
  a later getter. The model rejects the program as a use of an
  uninitialized value.
- `i1566_1`, `i1566_2` and `i1577`: the indices into an `Int` that an
  assignment reads after its value.
- `i1574`: what a returned reference in the index of an assigned element
  points into dies before the value is evaluated.
- `i1576`: the holder of an assigned element dies before the argument
  that the value was made from, when both are `var` parameters.

Next: the literal `[k]` of one `Int` and the literal that a returned
reference points into, then the indices into an `Int`, probed in every
kind of operation.

## Folded issues

On 2026-12-17 these single-program issues were closed into this feature. Each `iNNNN` program is the issue's own example, recorded later with the rest.

- #308, Read the places of a literal nested in a literal operand late: no whole program; its examples are still to be written as probes
- #1131, Destroy a value before a late getter that shares its literal with a direct read: `i1131`
- #1452, Read a place in a one-element literal in turn with late subscripts: `i1452`
- #1463, Reject a place that a late getter invalidates in calls and operators: no whole program; its examples are still to be written as probes
- #1464, Keep a one-element literal apart from the place it reads: no whole program; its examples are still to be written as probes
- #1532, Copy and move one place in the same literal: `i1532.mojo.held`
- #1533, Keep what a returned reference in a late getter's index points into: `i1533.mojo.held`
- #1539, Build a literal that a returned reference points into when the call reads its arguments: `i1539`
- #1541, Accept a move in the index of a subscript read late after a literal that reads the place: `i1541`
- #1550, Read what late getters refer to once all of them have run: `i1550`
- #1566, Read every index into an Int after the value of an assignment: `i1566_1`, `i1566_2`
- #1574, Destroy what a list index last uses when a call returns the index by reference: `i1574`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`
- #1577, Call the getter of a late index twice when its struct has a setter: `i1577`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
