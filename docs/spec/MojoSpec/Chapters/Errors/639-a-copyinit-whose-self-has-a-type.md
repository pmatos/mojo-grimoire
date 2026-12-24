# A `__copyinit__` whose `self` has a type

```
struct T(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __copyinit__(out self: Self, other: Self):
        self.n = other.n

def main():
    pass
```

The compiler gives `self` the type of the struct where it is written, so it
reports `uninitializedUse`: every field has a value, but no initializer was
called. The specification gives the `self` of every `out` method but an
initializer the type `None`, and reports `unknownAttribute`. The same holds for
`__moveinit__`
([#639](https://github.com/pmatos/mojo-grimoire/issues/639)).
