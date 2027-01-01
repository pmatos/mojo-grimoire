## A function that tells a parameter of a struct

```
struct Box[T: Copyable & Deinitable & Writable]:
    var v: Self.T

    def __init__[F: def() -> Self.T](out self, f: F):
        self.v = f()


def g() -> Int8:
    return 3


def main():
    print(Box(g).v)
```

The result of `g` tells that `T` is `Int8`, and the compiler prints `3`. The specification takes this from
the argument of a function, but not from that of an initializer, and rejects the call as
`noMatchingInit`. With `Box[Int8](g)` both print `3`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
