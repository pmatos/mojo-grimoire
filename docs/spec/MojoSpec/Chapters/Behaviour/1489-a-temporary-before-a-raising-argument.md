# A temporary before a raising argument

```
@fieldwise_init
struct Tag(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)

def consume(var first: Tag, second: Int):
    print("called", first.n, second)

def main():
    var r = range(0)
    try:
        consume(Tag(9), next(r))
    except err:
        print("caught", err)
    print("after")
```

The compiler destroys `Tag(9)` when the second argument raises. It
prints `drop 9`, then `caught StopIteration`, then `after`. The
specification omits the first line. This also happens without a
range when the second argument calls a function that raises, or
searches a list for an element that is absent.

When the getter of a subscript read late raises, the specification
destroys what the operation's other operands made, with these exceptions:

- A value made in the index of another such subscript, as `C(3)` in
  `two(e[0], a[C(3)])`.
- What the same literal has loaded before, a copied place or the result of
  a getter, as in `show([c, w[0], w[1]])`.
- What a literal made that is not an argument of a call, as `C(1)` in
  `var z: List[C] = [C(1), w[0]]`, or an argument of `len` or `extend`.

([#1489](https://github.com/pmatos/mojo-grimoire/issues/1489)).
