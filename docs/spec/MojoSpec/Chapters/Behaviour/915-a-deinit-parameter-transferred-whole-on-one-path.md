# A `deinit` parameter transferred whole on one path

```
    def get(deinit self, c: Bool):    # fields a: C, then b: C
        if c:
            self^.other()
        else:
            print("no", self.b.id)
        print("tail")
```

With `c` false, the compiler destroys `self` whole after its last use
on the path that keeps it, and the struct's `__deinit__` runs: `no 2`,
`wdrop 1 2`, `drop 1`, `drop 2`, `tail`. The specification destroys it
field by field and never runs `__deinit__`: `drop 1`, `no 2`, `drop 2`,
`tail` ([#915](https://github.com/pmatos/mojo-grimoire/issues/915)).
