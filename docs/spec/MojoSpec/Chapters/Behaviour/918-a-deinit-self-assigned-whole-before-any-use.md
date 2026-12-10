# A `deinit self` assigned whole before any use

```
    def m2(deinit self):    # fields a: C, then b: C
        print("m2")
        self = X(C(5), C(6))
        print("tail")
```

The compiler destroys the old value before the body runs: `drop 1`,
`drop 2`, `xdrop`, `m2`. The specification destroys it at the
assignment: `m2`, `drop 1`, `drop 2`, `xdrop`
([#918](https://github.com/pmatos/mojo-grimoire/issues/918)).
