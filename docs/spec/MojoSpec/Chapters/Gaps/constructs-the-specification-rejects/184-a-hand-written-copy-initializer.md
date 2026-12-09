## A hand-written copy initializer

With `Res` a `Movable` struct with one field `id`:

```
@fieldwise_init
struct S(Copyable):
    var r: Res
    def __init__(out self, *, copy: Self):
        print("copying")
        self.r = Res(copy.r.id)
```

The compiler calls the initializer for `s.copy()`, and prints `copying`.
The specification does not define a keyword-only parameter
([#184](https://github.com/pmatos/mojo-grimoire/issues/184)). A
`__copyinit__` or `__moveinit__` whose `self` is declared `out self: Self`
is rejected with `unknownAttribute` where the compiler reports
`uninitializedUse`, since the specification gives every `out` method's
`self` the type `None` ([#639](https://github.com/pmatos/mojo-grimoire/issues/639)).
