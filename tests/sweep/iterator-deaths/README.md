# Feature: what an iterator keeps alive

Part of the feature "iterators" of the rule loop (#1825)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): which
iterators end the references to what they walk, when a list that a loop walks dies, and
what a loop does with the elements when it stops early or takes tuples apart.
What an iterator is, and what it costs, is in
[iterator-values](../iterator-values/README.md).

The programs print `copy`, `move` and `del` with the number of a value, and a
copy has 100 more than its original.

## Rule

1. **Which iterators end references** (`rf_*`). Take `ref a = xs[0]`, and then an iterator over `xs`.
   - To make an iterator changes nothing: `iter`, `enumerate`, `cycle`, `take`, `product` of `xs` leave `a` valid
     (`rf_n1`, `rf_n6`, `rf_n10`, `rf_n11`, `rf_u5`, `rf_u11`).
   - An iterator over a list holds a pointer through which the list may change. Each call that is given one, or that
     asks it for an element, may use it, and ends `a`: `next(it)`, `iter(it)`, `it.copy()`, a tuple made with it,
     and a function that makes another iterator of it (`rf_n2`, `rf_n3`, `rf_n5`, `rf_n8`, `rf_n13`, `rf_n20`, `rf_u8`, `rf_u9`).
   - To move an iterator that a function made is such a call (`rf_t9`), and so is a loop over the iterator that `d.keys()` made (`rf_u2`). One over a
     list copies its bits, so its copies and moves are no calls, and a loop over it is none either (`rf_t1`, `rf_t2`, `rf_t8`, `rf_u1`, `rf_u6`, `rf_u7`).
   - A loop over `enumerate`, `cycle` or `product` of the list ends `a` (`rf_n7`, `rf_n12`, `rf_n18`, `rf_q3`, `rf_q9`), and so does one over a dictionary's
     iterator (`rf_n19`, `rf_u3`). `zip` and `take` of a list only read it (`rf_n4`, `rf_n6`, `rf_q7`, `rf_t5`), and so do all of them
     when the list itself may not change (`rf_n17`) or when a `product` gets one place twice (`rf_m7`).
2. **One place given twice.** `enumerate`, `cycle` and `product` may change the list that they are given by name, and `zip`,
   `take` and `drop` only read it.
   - `product(ts, ts)` names one place twice, and both arguments only read it then (`rf_m6`, `rf_m7`).
   - An iterator that is made in between is not that place. So `product(take(ts, 1), ts)`, `product(ts, iter(ts))`
     and `zip(enumerate(xs), xs)` are `argumentExclusivity` (`rf_q8`, `rf_m1` to `rf_m5`, `rf_m8`, `rf_m9`, `zs_e8`, `zs_e9`, `zs_e11`, `zs_e13` to `zs_e15`),
     and what only reads on both sides is valid: `product(take(ts, 1), take(ts, 1))` and `zip(take(ts, 1), ts)` (`zs_e10`, `zs_e12`).
   - Two views of one list may be given when the list may not change (`zs_e2`, `zs_e3`, `zs_e4`, `zs_e7`). When it may, they are two
     references through which it may change, also in `zip(p, p)` of a parameter `p: Span[Int, _]` (`zs_e1`, `zs_e5`, `zs_e6`).
3. **A list that a loop only counts** (`fr_*`). When the loop's variable has a name that the body never uses,
   nothing refers to the elements, and a list that nothing else needs dies before the first round (`fr_a7`, `fr_a9`, `fr_a13`, `fr_d13`, `fr_d14`).
   - So it is with `iter(xs)`, `reversed(xs)`, a slice, `ref p`, an iterator that a variable holds, a field, and a comprehension
     (`fr_d1` to `fr_d5`, `fr_d7`, `fr_a6`, `fr_a11`, `fr_a14`). The body may then give the variable another list (`fr_d8`).
   - `_` is no such name, and neither is a pattern: with them the list lives until the loop ends (`fr_d10`, `fr_d11`, `fr_d12`).
   - A later use of the list, in the body or in a loop around it, keeps it, and so does `_ = p` (`fr_a4`, `fr_a8`, `fr_a15`, `fr_a16`, `fr_a17`, `fr_d9`).
   - A use of the name that never runs is no use: under `if False`, in the `else` of `if True`, in `while False`, after `False and`,
     after a `continue`, in the part of a conditional that is never chosen, and in an `except` that nothing reaches (`fr_n_*`,
     `fr_d15`, `unreached_parts`). It is checked all the same: `p.n = 3` there is `immutablePlace` (`fr_n_asg2`).
   - An `except` is reached when something in its `try` can raise by its type: a `raise`, a call of a function that raises, `Int("3")`.
     Whether it ever does raise makes no difference (`up_u2_*`).
4. **A body that always leaves the loop** (`br_*`), as `print(x.n); break` does. The loop needs its iterator for one element alone.
   - First the element makes all its moves. Then what the iterator still holds dies, before the body: for `zip` in the order of its arguments,
     and for `product` first the element that it keeps, then its iterators from the last to the first, an inner
     `product` before the outer one (`br_h3`, `br_h4`, `br_h8`, `br_h10`, `br_r1` to `br_r5`, `br_s1` to `br_s3`).
   - An element that `__next__` returns is built in the loop's variable, one move less than in a loop that goes on (`br_h1`, `br_k5`, `br_k6`, `br_k8`).
     One that the body does not use moves once and dies (`br_k7`).
   - A body that may go on to the next round, as one with `break` under an `if`, is as any other (`br_k1`).
5. **Patterns** (`pa_*`). A loop over an iterator that owns its tuples, as `zip` and `enumerate` do, gives each round a tuple of its own.
   - When no part of the pattern is a plain name, that is, when each is `var x`, `_` or a pattern in parentheses, the parts move out of the
     tuple, and it ends (`pa_f1`, `pa_i2`, `pa_i3`, `pa_i9`, `pa_e2`, `pa_h9`).
   - A plain name stands for its part, and the tuple stays whole. A `var` beside it copies, which a type without implicit copies does
     not allow (`pa_e5`, `pa_e6`, `pa_f2`, `pa_f9` to `pa_f12`).
   - Each tuple inside is decided by itself: in `(x, y), var z` the outer one is taken apart and the inner one stays whole
     (`pa_f3`, `pa_f4`, `pa_h5`, `pa_h6`), and in `(var x, y), var z` the `var x` is a copy (`pa_f5`, `pa_f6`, `pa_f7`).
   - After a plain name in the text, what a later `var` takes waits in a place without a name and moves once more (`pa_f3`, `pa_j9`, `pa_j12`).
   - Names of a pattern without `var` may not change what they stand for, nor give it away (`pa_h1`, `pa_h2`, `pa_h3`).
   - Over a list that a variable holds nothing moves: `var` copies (`pa_g1`, `pa_g5`, `pa_g6`, `pa_j1`, `pa_k1`).
6. **The result of a call that may raise** (`ra_*`), as `next(it)` is.
   - `var p = f(1)` builds the value in `p`, as any call does, when a statement of the same block uses or assigns `p`
     (`ra_z2`, `ra_z4`, `ra_w1`, `ra_w2`, `ra_w4`, `ra_w6`). So does the first assignment of `var p: T` outside a `try` (`ra_n1`).
     Inside one, and over an older value, it moves there (`ra_n2`, `ra_n4`).
   - When nothing uses it, the value moves once more, after the arguments without a name have died, and dies (`ra_z1`, `ra_z3`, `ra_z9`, `ra_c2`,
     `ra_c6`, `ra_c11`). A use inside a branch or a loop alone also makes this move (`ra_p6` to `ra_p9`, `ra_w3`, `ra_w5`).
   - A result that no name takes dies after the arguments of the call, and after the variables whose last use is the call. The result
     of a call that does not raise dies before them (`ra_p1`, `ra_p2`, `ra_p3`, `ra_p4`, `ra_v4`, `ra_v6`).

## What is left

- `rf_m3` and `rf_m9`: a `product` made beside another over the same list, which nothing asks for an element (#2501).
