# Fields of `self` read by the value that replaces one of them

```
    def __deinit__(deinit self):    # fields a: Res, then b: Inner
        self.b.r = pick(self.b.r, self.a)
```

The compiler destroys the two fields in the order the call reads them,
`self.b.r` and then `self.a`: `pick 2 1`, `drop res 2`, `drop res 1`. The
specification destroys `self.a` first. A `deinit self` parameter of
another method shows the same difference
([#799](https://github.com/pmatos/mojo-grimoire/issues/799)).
