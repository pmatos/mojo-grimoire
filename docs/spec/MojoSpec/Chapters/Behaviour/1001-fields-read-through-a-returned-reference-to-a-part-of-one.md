# Fields read through a returned reference to a part of one of them

```
    def m(deinit self, c: Bool):    # fields a: In (x: C, y: C), then b: C
        ref r = pick(c, self.a.x, self.b)
        print("start")
        print("r", r.id)
        print("tail")
```

Both fields die after the last use of `r`. The compiler destroys
`self.b` first: `r 1`, `drop 3`, `drop 1`, `drop 2`. The specification
destroys them in the order of the call's arguments: `r 1`, `drop 1`,
`drop 2`, `drop 3`. With two whole fields as the origins, both destroy
them in the order of the arguments
([#1001](https://github.com/pmatos/mojo-grimoire/issues/1001)).
