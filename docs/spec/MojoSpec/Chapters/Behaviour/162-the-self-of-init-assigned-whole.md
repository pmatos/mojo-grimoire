# The `self` of `__init__` assigned whole

```
    def __init__(out self, k: Int, var x: Res, var y: Res):
        ...
        self.show()
        print(t.id)
        self = Mk(-1, x^, y^)
```

The compiler destroys the old `self` right after its last use,
`self.show()`; the specification destroys it at `self = Mk(…)`
([#162](https://github.com/pmatos/mojo-grimoire/issues/162)).
