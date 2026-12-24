# Feature: comparisons of lists and arrays

Part of the features of #1891 and #2047
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
`xs == ys` and `xs < ys` ask of the elements, when these have operators of
their own.

## Rule

1. **`xs == ys` of two lists** is true at once when both are the same list, or
   views of the same elements: no element is asked (`sc_self`, `sc_lref`,
   `sc_selfel`, `sc_spanself`). So a list that holds a value that is no number
   equals itself, and its copy does not (`sc_lnan`).
2. **Otherwise the lengths decide first**, and then the elements in order, each
   by `!=`, up to the first that differs (`sc_l_N_*`). The `!=` of a type that
   declares only `==` is its negation (`sc_l_S_*`). A type whose `!=` never
   holds makes all lists of one length equal (`sc_raises`).
3. **`xs != ys` is no `xs == ys`**: it asks the same questions (`sc_*_ne_*`).
4. **Two arrays** have no such short way: an array that holds a value that is
   no number differs from itself (`sc_aself`, `sc_anan`).
5. **Arrays are ordered, lists are not** (`sc_l_I_lt`). For each position in turn
   the array asks `x < y` and then `y < x`, and the first answer that is true
   decides; no other operator of the elements is called (`sc_a_A_*`). Two arrays
   without a difference are equal: `<=` and `>=` hold, `<` and `>` do not.
6. **A literal on the left of a list or an array is compared from the right**:
   it is evaluated first, but the other operand's elements are asked, with the
   reflected operator (`sc_litl`, `sc_lit_*`).
7. **The elements need the operator**: `Equatable`, or `Comparable` for the order.
   Else the comparison is an error, also of two empty lists (`sc_noeq`,
   `sc_a_P_lt`), and in generic code an error of its own when no bound gives the
   operator (`sc_gennoeq`).

The operands are borrowed: a variable at its last use dies after the comparison,
the last declared first, and a temporary before the variables (`sc_tmr`).
A list inside a list, an array, an optional value, a tuple or a field is compared
by the same rule (`sc_nest*`, `sc_opt*`, `sc_tup`, `sc_fld`), and so is `x in xs`
(`sc_inl`).

## Probes

The structs of `compare1.template`: `S` has `==` and `<`, `N` has `==` and `!=`,
`A` all six operators, each printing its name and its operands; `P` gets its `==`
from its fields. In `sc_K_T_OP_CASE`, `K` is `l` for lists and `a` for arrays, `T` the
struct, and `CASE` says how the operands differ: `same`, in the first
element (`d0`) or the second (`d1`, `gt`), shorter or longer (`sh`, `lo`) or
empty (`em`, `e1`). `sc_m_*` call the method by its name.

## Status

The model agrees with 237 of the 238 probes. In `sc_spannan`, `Span(l.copy())` of a
temporary list has no model yet.
