## Implicit conversions

```
struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


def show(c: C):
    print(c.n)


def main():
    show(1)
```

The compiler makes a `C` of the argument `1` and prints `1`; the
specification has no decorator `@implicit` and rejects the program
([#1753](https://github.com/pmatos/mojo-grimoire/issues/1753)).
