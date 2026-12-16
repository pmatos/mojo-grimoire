# The index of an augmented assignment to an element

With `idx` and `v` functions that print their argument and return it:

```
def main():
    var xs = [1, 2, 3]
    xs[idx(2)] += v(3)
    print(xs[2])
```

The compiler evaluates the index once, and prints `idx 2`, `v 3` and `6`.
The specification evaluates it twice, and prints `idx 2` twice
([#1134](https://github.com/pmatos/mojo-grimoire/issues/1134)).

The same difference can exhaust an iterator in an assignment to a field.

```
def main() raises:
    var rs = [range(2, 9), range(2, 9)]
    rs[0].start = 2
    rs[1].start = 4
    var counter = range(2)
    rs[next(counter)].start += next(rs[next(counter)])
    print(rs[0].start, rs[1].start, counter.curr)
    print(List[Int](rs[0]), List[Int](rs[1]))
```

The compiler selects element 0 for the write and element 1 for the
call on the right. It prints `6 5 2` and `[6, 7, 8] [5, 6, 7, 8]`.
The specification calls `next(counter)` a third time and raises
`StopIteration`. Binding a reference to the target field first and
adding to that reference gives the compiler's result.

Using `range(9)` for each element and `curr` in place of `start` gives
the same results. The difference also occurs with no range fields.
With `var xs = [2, 4]` and a fresh `counter = range(2)`, the compiler
finishes `xs[next(counter)] += xs[next(counter)]` with `xs` equal to
`[6, 4]`. The specification again raises `StopIteration`.
