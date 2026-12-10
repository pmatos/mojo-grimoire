# A dying field read only in a loop

```
    def __deinit__(deinit self):    # fields a: C, then b: C
        var i = 0
        while i < 2:
            print("loop", self.a.id, i)
            i += 1
        print("after", self.b.id)
```

The compiler destroys `self.a` before the loop, and the loop then reads
its `id`: `drop 1`, `loop 1 0`, `loop 1 1`, `after 2`, `drop 2`. The
specification destroys `self.a` after the loop, at its last use:
`loop 1 0`, `loop 1 1`, `drop 1`, `after 2`, `drop 2`. A `deinit self`
parameter of another method shows the same difference
([#898](https://github.com/pmatos/mojo-grimoire/issues/898)).
