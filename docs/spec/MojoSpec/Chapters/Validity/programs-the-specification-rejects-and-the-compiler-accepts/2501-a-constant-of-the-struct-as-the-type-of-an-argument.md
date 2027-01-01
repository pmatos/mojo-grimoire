## A constant of the struct as the type of an argument

```
struct Box[T: Copyable & Deinitable & Writable]:
    comptime V = List[Self.T]

    @staticmethod
    def show(v: Self.V):
        print(v)


def main():
    Box.show([1, 2])
```

The list tells that `T` is `Int`, and the compiler prints `[1, 2]`. The specification finds no `T`
behind the name `Self.V`, and rejects the call as `arityMismatch`. An initializer has the same gap when
`V` is `Scalar[Self.dt]` or `SIMD[Self.dt, Self.n]`, where the class is `noMatchingInit`. With the type written
out, `v: List[Self.T]`, both print the list
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
