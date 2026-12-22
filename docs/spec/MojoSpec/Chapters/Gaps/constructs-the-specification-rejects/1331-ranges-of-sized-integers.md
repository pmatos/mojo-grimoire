## Ranges of other numbers

```
def main():
    for i in range(Int8(3)):
        print(i)
```

The compiler gives `i` the type `Int8` and prints `0`, `1` and `2`. The
specification takes only an `Int` for a bound of a range, and rejects the
program as `noMatchingInit`
([#1331](https://github.com/pmatos/mojo-grimoire/issues/1331)). So it does
with a range of floating-point numbers with a step, such as
`range(0.0, 1.0, 0.25)`
([#1028](https://github.com/pmatos/mojo-grimoire/issues/1028)).
