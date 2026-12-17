# Feature: operand order

The first feature taken through the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers the order in which one operation, such as a call, a method call,
an operator, `print`, a construction or an assignment, evaluates, moves,
copies and reads its operands. Destruction then follows the rule of
another feature: a value dies right after the last step that uses it.

## Hypothesis

Drawn from the recorded results quoted in #1131, #1134, #1254, #1452,
#1463, #1532, #1533, #1538 to #1541, #1550, #1569, #1574 and #1577. Not
yet confirmed by these probes.

An operation with operands `o1, …, on` runs in these steps, each step
left to right over the operands:

1. **Evaluate.** Every nested call that is not a late getter runs, depth
   first, and so does every index of a place. Each gives a value or a
   reference. An index is evaluated once, also in an augmented assignment.
2. **Locate.** Every place among the operands is located. Nothing is read
   yet, so a later step that changes what a place holds invalidates it.
3. **Transfer.** Each operand passed to a `var` parameter is copied or
   moved. A source whose last use this is dies here.
4. **Build.** Each literal operand is built from its elements, which read
   their places now.
5. **Late getters.** Each subscript of a struct that declares both
   `__getitem__` and `__setitem__` calls its getter now. A move into the
   getter's own `var` argument happens at this call, not in step 3. In an
   augmented assignment such a getter runs twice, for the read and for the
   write.
6. **Read.** Plain places, and the references that calls and getters
   returned, are read.
7. **Run.** The operation runs. In an assignment that builds a value in
   place, the old value dies once steps 1 to 6 are done, before the
   operation runs.

## Probes

Each program prints what it does, so the order of its lines shows the
order of the steps. All were written for this hypothesis; none is
recorded yet.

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

## Status

Step 1 of the loop (hypothesis and probes). Next: record every probe on
the pinned compiler, then rewrite the hypothesis into the rule that
explains all of them.
