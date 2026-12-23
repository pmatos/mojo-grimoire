# Feature: the moves inside a list

Part of the feature "everyday functions" (#1824) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). It
completes [transfers](../transfers/README.md), which says when a value moves
into a list, with the moves that the methods of a list make of its elements.
They show when the type of the elements declares a move initializer that
prints.

## Rule

This rule explains the recorded result of every probe in this folder.

A list keeps its elements side by side, so its methods move them.

1. **An element that comes in**, from `append`, `insert`, `extend` or
   `unsafe_set`, is moved into its place once, whether it was transferred,
   copied or made for the call (`lm_ap_*`, `lm_us_*`). `unsafe_set`
   destroys the old element before that. `xs[i] = v` moves `v` only when it
   was transferred (`lm_set`, `lm_setv`).
2. **More room.** A list that needs more room first moves all its elements
   to the new storage, the first first (`lm_ap_g`, `lm_rs_*`). The room
   goes from 0 to 1 and then doubles, or is what `reserve`, `resize` or
   `extend` asks for, if more. This comes after the arguments, and before
   any other move or copy of the method (`lm_self_g`, `lm_extsp_g`).
3. **`insert(i, v)`** moves the elements from the last down to the one at
   `i`, each one place up, and then `v` in (`lm_ins*`, `lm_in*`).
4. **`pop(i)`** moves the element out of its place, then each one behind it
   one place down, and then moves the result out of the method: two moves
   for the element, also when it is the last (`lm_pop*`).
5. **`reverse()`** exchanges the first and the last element, then the next
   pair, and `swap_elements(i, j)` its two. An exchange moves the first,
   the second and the first again; an element is not exchanged with itself
   (`lm_rev*`, `lm_sw*`).
6. **No move**: `shrink`, `clear` and the move of a whole list (`lm_shrink`,
   `lm_clear`, `lm_mvl`). A list that is an element moves as a whole
   (`lm_nest`). `resize`, `copy` and `extend` by a span copy, and move
   nothing but what more room takes.
7. The elements of a list literal are moved into it wherever the literal
   stands, also as an argument (`lm_ext_*`), and a value is moved into the
   `Optional` that holds it (`lm_opt`).

In a name, `_g` stands for a list that is full and must grow, and `_r` for
one with room.

## In the model

The model follows points 1 to 6. It does not follow point 7: a list literal
that is an argument moves no element, nor does an `Optional`. `+=` with a list
whose elements are no numbers is not read (`lm_iadd*`), a `List` made from a
slice lacks some moves (`lm_slice`), and a test of a list, as in `while xs:`,
copies the elements (`lm_forpop`). The list is in `behind.json`.

## Not recorded

`xs + ys` and `xs * n` on lists of such elements copy and move in an order
that is not worked out here.
