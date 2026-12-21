# A temporary before a raising argument

```
@fieldwise_init
struct C(ImplicitlyCopyable, Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct W(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1]

    def __getitem__(self, i: Int) raises -> C:
        if i == 1:
            raise Error("e")
        return C(10 + i)

    def __setitem__(mut self, i: Int, v: C):
        pass


def show(l: List[C]):
    print(len(l))


def main():
    var w = W()
    var c = C(1)
    try:
        show([c, w[0], w[1]])
    except err:
        print("caught", err)
    print("after", c.n)
```

The compiler destroys the copy of `c` and the result of `w[0]`, both
loaded into the literal, when the getter of `w[1]` raises. It prints
`del 10`, then `del 1`, then `caught e`, `after 1` and `del 1`. The
specification omits the first two lines.

When the getter of a subscript read late raises, the specification
destroys what the operation's other operands made, with these exceptions:

- What the same literal has loaded before, a copied place or the result of
  a getter, as above.
- What a literal made as an argument of `len` or `extend`, as `C(1)` in
  `len([C(1), w[0]])`.

([#1489](https://github.com/pmatos/mojo-grimoire/issues/1489)).
