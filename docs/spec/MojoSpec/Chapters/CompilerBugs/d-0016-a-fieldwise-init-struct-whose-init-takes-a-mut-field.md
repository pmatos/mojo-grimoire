# A `@fieldwise_init` struct whose `__init__` takes a `mut` field (D-0016, provisional)

```
@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, mut x: Int):
        self.x = 7
```

The compiler crashes. The specification takes the explicit `__init__` as
an overload of the fieldwise initializer, as for a field of another type,
such as `List[Int]`. The fieldwise initializer takes an `Int` as
`imm`, so `S(4)` takes it, and so does `S(k)` of a variable `k`.
