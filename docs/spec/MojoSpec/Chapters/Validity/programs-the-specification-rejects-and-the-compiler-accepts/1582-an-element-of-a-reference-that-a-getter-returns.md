## An element of a reference that a getter returns

```
struct G(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("gget", i)
        return self.a


def inc(mut x: Int, y: Int):
    x += y


def main():
    var g = G()
    inc(g[0][0], 3)
    print(g.a)
```

`G` declares a getter that returns a reference into it and no setter, so
`g[0]` is a place. The compiler calls the getter once, passes the element
`[0]` of the `Int` it refers to, and stores it back through the
reference: `gget 0`, `3`. The specification takes such a subscript as a
place only as a whole argument, as the receiver of a struct's method, and
under a field or an element of the target of `=`. Under a field or an
element anywhere else, as in `g[0][0]` here, `inc(h[0].n, 2)` or
`print(h[0].n)`, as the target of `op=`, or as the receiver of a list's
method, it rejects it as `notAList`
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
