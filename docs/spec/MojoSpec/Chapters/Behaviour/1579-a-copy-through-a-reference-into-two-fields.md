# A copy through a reference into two fields

```
struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref x: W, ref y: W) -> ref [x, y] W:
    return x


struct S(Movable):
    var b: W
    var a: W

    def __init__(out self):
        self.b = W(2)
        self.a = W(1)

    def f(deinit self):
        var z = pick(self.b, self.a)
        print("z", z.n)


def main():
    var s = S()
    s^.f()
```

The reference that `pick` returns may point into both fields. The compiler
destroys them in the order of the reference's origins: `del 1`, `del 2`,
`z 2`, `del 2`. The specification destroys them in the order of the
arguments: `del 2`, `del 1`, `z 2`, `del 2`
([#1579](https://github.com/pmatos/mojo-grimoire/issues/1579)).
