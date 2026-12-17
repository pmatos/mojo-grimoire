# A trait of a struct that an initializer names

```
struct A(Copyable):
    var copy: Int

    def __init__(out self, s: S):
        self.copy = 1


struct S(Nope):
    var x: Int


def main():
    pass
```

The compiler checks the conformances of a struct that an initializer's
signature names as it resolves the initializer. So it reports the unknown
trait of `S`, `unknownVariable`, before the `copy` clash of `A`. The
specification reports the clash first, `duplicate`. The same holds for two
initializers with the same signature that names `S`
([#873](https://github.com/pmatos/mojo-grimoire/issues/873)).
