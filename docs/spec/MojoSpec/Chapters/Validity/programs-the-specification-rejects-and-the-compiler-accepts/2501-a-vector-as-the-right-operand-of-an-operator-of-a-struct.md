## A vector as the right operand of an operator of a struct

```
struct Q(Copyable):
    var v: Int32

    def __init__(out self, v: Int32):
        self.v = v

    def __eq__(self, o: SIMD[DType.int32, 2]) -> Bool:
        return self.v == o[0]


def main():
    var q = Q(1)
    print(q == SIMD[DType.int32, 2](1, 2))
```

The compiler calls `__eq__` and prints `True`. The specification rejects the comparison as
`typeMismatch`, and so it does `q + v` with an `__add__` that takes a vector. Both accept a method with a plain name that takes one
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
