## A value that converts to a struct with parameters

```
struct Box[n: Int]:
    var size: Int

    @implicit
    def __init__(out self, v: Array[Int, Self.n]):
        self.size = Self.n


def f[n: Int](b: Box[n]):
    print(b.size)


def main():
    f(Array[Int, 3](fill=1))
```

The array converts to a `Box[3]`, which tells that `n` is `3`, and the compiler prints
`3`. The specification takes nothing for `n` from a value that an initializer converts, and rejects
the call as `typeMismatch`. A vector for `SIMD[DType.int8, Self.n]` and a number for
`Scalar[Self.dt]` meet the same gap. The call `Box(v)`, the braces `f({v})` and a call that gives `n` do not
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
