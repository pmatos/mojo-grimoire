## Ranges of sized integers

```
def main():
    for i in range(Int8(3)):
        print(i)
```

The compiler gives `i` the type `Int8` and prints `0`, `1` and `2`. The
specification takes only an `Int` for a bound of a range, and rejects the
program as `noMatchingInit`
([#1331](https://github.com/pmatos/mojo-grimoire/issues/1331)).
