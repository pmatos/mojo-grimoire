# Feature: BitSet

The probes and the rule of `BitSet`, a part of #2061
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Its
other folders are listed in [deque](../deque/README.md).

In one sentence: `BitSet[n]` is a set of numbers from 0 to `n - 1`.

## Rule

1. `BitSet[n]()` is empty, `BitSet[n](v)` takes a `SIMD` of `n` `Bool`s, and
   `BitSet[n](resized_from=b)` the elements of `b` that are below `n`
   (`bs_basic`, `bs_simd`, `bs_resize*`). With `n` of 0 or less it stays empty
   (`bs_zero`, `bs_neg`). `b.size` is `n` (`bs_size`).
2. `set(i)`, `clear(i)`, `toggle(i)` and `test(i)` change or ask for one
   number; `set_all`, `clear_all` and `toggle_all` change all `n`
   (`bs_all*`). `b.test_range[v, lo=i, hi=j]()` is true if `test(k)` is `v`
   for each `k` from `i` up to `j`, by default for all (`bs_range`); with
   `i < 0`, `j <= i` or `j > n` the instantiation fails, `lo` and `hi` need
   their names, and `v` is a `Bool` (`mo_g_*`). A number
   outside stops the program, also when it is a constant (`bs_oob*`), and a
   text is no number (`bs_bad_arg`). `n` may be a parameter (`bs_param`), and
   `bs_sieve` is a longer use.
3. `union`, `intersection` and `difference` give a new set (`bs_ops`). There
   are no operators, `==`, loop or `in` (`bs_operators`, `bs_eq`, `bs_iter`,
   `bs_in`).
4. `len(b)` counts the elements, `b` is true if there is one, `print` writes
   them in order, `{3, 7}`, and `repr` writes `BitSet[10]({3, 7})`
   (`bs_basic`). A copy is explicit (`bs_copy`, `bs_copy_m`).
