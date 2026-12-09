# A `@fieldwise_init` struct whose `__init__` takes a `mut` field (D-0016, provisional)

```
@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, mut x: Int):
        self.x = 7
```

The compiler crashes. The specification rejects the struct as
`duplicate`, as the compiler does when the parameter is `x: Int` or
`var x: Int`: the struct declares its fieldwise initializer twice.
