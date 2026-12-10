# A reference to the whole of a value that dies field by field

```
    def get(deinit self):    # fields a: C, then b: C
        ref r = self
        print("start")
        print("x", r.a.id)
        print("tail")
```

The compiler destroys `self.b`, which is never used, before the body
runs: `drop 2`, `start`, `x 1`, `drop 1`, `tail`. The specification keeps
every field alive until the last use of `r`: `start`, `x 1`, `drop 1`,
`drop 2`, `tail`. A `__deinit__` with the same body shows the same
difference ([#917](https://github.com/pmatos/mojo-grimoire/issues/917)).
