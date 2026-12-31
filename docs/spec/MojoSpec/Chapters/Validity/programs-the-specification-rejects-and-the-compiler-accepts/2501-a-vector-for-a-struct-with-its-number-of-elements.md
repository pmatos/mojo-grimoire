## A vector for a struct with its number of elements

```
struct Box[n: SIMDLength]:
    var v: SIMD[DType.int8, Self.n]

    @implicit
    def __init__(out self, v: SIMD[DType.int8, Self.n]):
        self.v = v


def f[n: SIMDLength](b: Box[n]):
    print(b.v)


def main():
    f(SIMD[DType.int8, 2](1, 2))
```

The vector converts to a `Box[2]`, which tells that `n` is `2`, and the compiler prints
`[1, 2]`. The specification finds no `n` where the type of the initializer's argument is a
vector, and rejects the call as `typeMismatch`. The braces `f({v})` meet the same gap
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
