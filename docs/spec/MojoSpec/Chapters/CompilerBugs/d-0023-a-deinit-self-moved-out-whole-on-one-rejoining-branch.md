# A `deinit self` moved out whole on one rejoining branch (D-0023, provisional)

```
    def get(deinit self, c: Bool):    # W's fields a: C, then b: C; W's
        if c:                         # __deinit__ prints wdrop and both ids,
            self^.other()             # C prints drop and its id when destroyed
        else:
            print("no", self.b.id)
        print("tail")
```

With `c` false, the compiler destroys `self` whole after its last use on
the path that keeps it, and the struct's `__deinit__` runs: `no 2`,
`wdrop 1 2`, `drop 1`, `drop 2`, `tail`. Inside `__deinit__` itself, the
same `if` makes `__deinit__` run again and again until the stack
overflows. The specification destroys the fields one by one after their
last uses and never runs `__deinit__` there, as the compiler does when the
moving branch ends in `return`: `drop 1`, `no 2`, `drop 2`, `tail`
([#915](https://github.com/pmatos/mojo-grimoire/issues/915)).
