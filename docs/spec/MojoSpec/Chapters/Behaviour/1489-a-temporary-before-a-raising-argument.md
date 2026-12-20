# A temporary before a raising argument

```
@fieldwise_init
struct C(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct E(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1]

    def __getitem__(self, i: Int) raises -> Int:
        raise Error("e")

    def __setitem__(mut self, i: Int, v: Int):
        self.l[0] = v


struct A(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1]

    def __getitem__(self, c: C) -> Int:
        return c.n

    def __setitem__(mut self, c: C, v: Int):
        self.l[0] = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var e = E()
    var a = A()
    try:
        two(e[0], a[C(3)])
    except err:
        print("caught", err)
    print("after")
```

The compiler destroys `C(3)`, made in the index of `a`, when the getter
of `e` raises. It prints `del 3`, then `caught e`, then `after`. The
specification omits the first line.

When the getter of a subscript read late raises, the specification
destroys what the operation's other operands made, with these exceptions:

- A value made in the index of another such subscript, as `C(3)` above.
- What the same literal has loaded before, a copied place or the result of
  a getter, as in `show([c, w[0], w[1]])`.
- What a literal made that is not an argument of a call, as `C(1)` in
  `var z: List[C] = [C(1), w[0]]`, or an argument of `len` or `extend`.

([#1489](https://github.com/pmatos/mojo-grimoire/issues/1489)).
