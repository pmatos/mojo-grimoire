# An assigned field read inside an expression

```
struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct D(Movable):
    var w: W
    var u: W

    def __init__(out self):
        self.w = W(4)
        self.u = W(5)


def main():
    var a = W(1)
    var d = D()
    d.w = a
    var k = (d.w.n + 0) + d.u.n
    print(k)
```

The compiler destroys `d.w` after its last use, the read in the addition, and
`d.u` after its own: `del 4`, `del 1`, `del 1`, `del 5`, `6`. In the
specification the program gets stuck after `del 4`, `del 1`, `del 1`, because
it destroys `d` whole although `d.w` is gone. A `return` that reads such a
field through a returned reference gets stuck too
([#1578](https://github.com/pmatos/mojo-grimoire/issues/1578)).
