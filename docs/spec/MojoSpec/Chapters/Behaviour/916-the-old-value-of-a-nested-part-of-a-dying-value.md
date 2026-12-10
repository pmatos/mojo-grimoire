# The old value of a nested part of a value that dies field by field

```
    def m(deinit self):    # fields a: In (x: C, y: C), then b: C
        print("x", self.a.x.id)
        print("mid", self.b.id)
        self.a.x = C(9)
        print("after", self.a.y.id)
```

The compiler destroys the old value of `self.a.x` at its last use:
`x 1`, `drop 1`, `mid 3`, `drop 3`. The specification destroys it at
the assignment: `x 1`, `mid 3`, `drop 3`, `drop 1`. A `__deinit__` with
the same body shows the same difference
([#916](https://github.com/pmatos/mojo-grimoire/issues/916)).
