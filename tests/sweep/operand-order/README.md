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

## Status

Every probe is recorded, and the rule above explains each result but one. The
model follows it on 155 of the 161 probes. The other six:

- In `d_literal_*`, `d_two_literals_first_with_ref_getter` and
  `d_getter_in_literal_index`, the compiler loads an element before it calls
  the getter of a later one. The model calls the getters of a literal first
  (#1533, #1550).
- In `d_print_int_index_then_call`, the compiler reads the index into an `Int`
  after the next operand of `print` has run. The rule does not cover such an
  index outside an assignment yet.

Next: model the order of a literal's elements, and probe the indices into an
`Int` in every kind of operation.
