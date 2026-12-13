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
