# A part of a returned reference taken by name (D-0033, provisional)

```
struct S(Movable):
    var a: W            # W prints "del" and its id when destroyed
    var b: W
    var v: V            # V holds one field b: W

    def wv(ref self) -> ref [self] V:
        return self.v

    def go(deinit self):
        ref r = self.wv()
        print("a", self.a.id)
        print("r", r.b.id)
```

With `a`, `b` and `v.b` holding 1, 2 and 10, the compiler takes `r.b`
to be `self.b`. It destroys `self.v.b` first, then reads it through `r`,
and prints `del 10`, `a 1`, `del 1`, `r 10`, `del 2`.

The signature says only that `r` points somewhere in `self`, so the
specification keeps all of `self` alive until the last use of `r`, and
prints `a 1`, `r 10`, `del 1`, `del 2`, `del 10`. A part of a reference
that a call returns is read where all of its origin is read, and a value
is not built in place in that origin from such a part: with `inner`
returning `ref [self] V`, `s.ws[0] = mk(s.inner().z)` is rejected
(`argumentExclusivity`), as `s.ws[0] = mk(s.wz())` is when `wz` returns
`ref [self] W`, since `mk` may read the old element.
