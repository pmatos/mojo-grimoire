# Feature: std.itertools

Part of the feature "iterators" of the rule loop (#1825)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`count`, `take`, `drop`, `take_while`, `drop_while`, `cycle`, `repeat` and
`product`. The functions of the prelude, `enumerate`, `zip`, `map`, `filter`
and `reversed`, are in [iterators](../iterators/README.md), whose rule holds
here too: what a loop binds, and when an iterator asks for an element.

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The hypothesis was that each function costs a
fixed number of moves for a step, as those of the prelude do. It held, but
for `product`, which copies the element of its first argument once more for
each pair.

1. **The functions.** Each must be imported (`i_noimp`).
   - `count(start=0, step=1)` gives `start`, `start + step`, …, without end,
     and wraps around at the bounds of `Int` (`i_basic`, `i_edges`,
     `ie_countkw`, `ie_countzero`).
   - `take(it, n)` ends after `n` elements, and `drop(it, n)` leaves out the
     first `n`. An `n` below 1 takes none and drops none (`i_edges`,
     `i_dropneg`).
   - `take_while(it, p)` ends at the first element that `p` refuses.
     `drop_while(it, p)` leaves elements out up to that one, and asks `p` no
     more after it (`ie_predord`, `ie_dropord`).
   - `cycle(it)` starts again at the end. One with nothing in it ends
     (`i_edges`).
   - `repeat(x, times=n)` gives `n` copies of `x`. `times` is given by name
     only (`i_repeatpos`), and `x` must be copyable (`ie_repmove`).
   - `product(a, …)` takes two to four iterables, and its last one changes
     fastest (`ip_prod3`, `ie_one`, `ie_five`).
2. **What they take.** An iterable is what a `for` loop takes, but a `String`
   (`i_str`): a list, a range, an array, a `Dict` or another of these
   functions (`i_compose`, `ie_cyclearr`, `ie_dict`, `it_nest`, `it_enum`). The
   function of `take_while` and `drop_while` takes one element and gives a
   `Bool`. Anything else is `noMatchingInit` (`ie_int`, `ie_cnt`,
   `ie_pred`, `ie_pred2`).
   Two arguments of a `zip` or a `product` that use one variable, where one may
   change it, are `argumentExclusivity` (`i_dict`, `ij_*`). `enumerate(xs)`,
   `cycle(xs)` and `product(xs, …)` may change `xs`; `take`, `drop`,
   `take_while`, `drop_while`, `map` and `zip` only read it. `product` walks a
   list that it is given itself as one that may change, which another list
   may share and an iterator may not: `product(xs, xs)` is accepted, and
   `product(xs, take(xs, 1))` is not.
3. **What a step costs,** where taking an element from a borrowed list copies
   it and from an owned one moves it (`im_*`, `io_*`):

   | Iterator | To give one element, it |
   | --- | --- |
   | `take(it, n)` | takes one from `it` and moves it twice |
   | `drop(it, n)` | takes one and moves it once; one left out is destroyed after that move |
   | `take_while(it, p)` | takes one, moves it once, calls `p`; if `True` moves it once more, else destroys it and ends |
   | `drop_while(it, p)` | the same, but goes on after one it destroys; from the first that it keeps on, calls `p` no more and moves twice |
   | `cycle(it)` | takes one and moves it twice |
   | `repeat(x, times=n)` | copies the `x` it holds, which it got by a copy and a move |
   | `product(a, b)` | holds one of `a`, taken and moved twice; for each of `b`, takes and moves it once, copies the held one and moves the copy, and moves the one of `b` once more |

   What the loop does with the element after that is the rule of
   [iterators](../iterators/README.md). One that the body does not use dies
   before the body runs (`it_go`).
4. **`product`** has a version that reads its iterables and one that owns them,
   and the cheaper one is called as for the other functions. The one that owns
   needs to walk all but the first again, so these must be iterators that own no
   elements: `product(xs^, count())` moves the elements of `xs` out (`ir_72`,
   `ir_84`). The one that reads copies each element even from a list given with
   `^`. No iterator that owns elements can be read, so `product(xs, take(ys^, 1))`
   is `noMatchingInit` (`ij_product_take_1_2_1`).

   The lists die at the end of the loop, first the held elements and then the
   last list (`ix_oo`, `ix_ob`, `ix_bo`, `ip_prodown`). A held element dies when
   the next one is there, or when there is none. When the others have no element
   for two elements of the first iterable, the product ends
   (`iw_product_none`).
   With three and four iterables it is the product of the first with the
   product of the others: each level adds its moves (`ix_obb`, `ix_oob`,
   `ix_boo`).
5. **As values.** The results are values: `var it = take(xs, 2)`, `next(it)`,
   and `for x in it`, which walks a copy (`it_var`, `it_next`, `it_go`). They
   have no length, cannot be printed or reversed (`ie_len`, `ie_print`,
   `ie_rev`), and `List(…)` makes a list of one (`ie_listof`).
6. An owned list of a type that cannot be copied cannot be given to `cycle`
   (`io_cycle`): the compiler's message has no class.

7. An iterator that is given `repeat(x, times=n)` moves or copies the `x` that
   it holds a few times more before the loop starts (`ir_61`, `ir_68`, `ir_71`).

## In the model

Loops over these functions, and over what `enumerate`, `zip`, `map` and `filter`
make of them, follow points 1 to 4. Each function changes the steps by which
the loop takes an element (`Parse/IteratorSteps.lean`). Outside the subset, and
listed in `behind.json`:

- the results as values (point 5), and point 7 for a type of the program;
- predicates that are a `lambda` or a function inside a function;
- `drop_while` anywhere but in the first place of a loop, as in
  `zip(xs, drop_while(ys, p))`;
- `cycle` of a list that it owns, of a type of the program, and of an iterator
  that leaves elements out or is a product;
- in `product`, every iterable but the first must be one that can start again:
  a list, an array, a range, `count`, `repeat`, or `enumerate`, `map` and
  `take` of these;
- a `Dict` as an iterable.

The model lets the lists of a `product` die in another order when one that no
place holds stands before one that a variable holds (`ix_ob`, `ix_obb`,
`ix_oob`), and the held elements too early in a loop whose body always ends it
(`iw_product_break`).
