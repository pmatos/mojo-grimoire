# A returned reference to a field assigned whole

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


def two(ref x: W, ref y: W) -> ref [x, y] Int:
    return x.n


def f() -> Int:
    var a = W(1)
    var b = W(2)
    var d = D()
    d.w = a
    return two(d.w, b)


def main():
    print(f())
```

A `return` reads the field `d.w`, which was assigned whole, through a
reference that `two` returns. The compiler destroys the field once, then
`d.u` and `b`, and prints `del 4`, `del 1`, `del 1`, `del 5`, `del 2`, `1`.
In the specification the program gets stuck after `del 5`, because it
destroys a value that is already gone
([#1592](https://github.com/pmatos/mojo-grimoire/issues/1592)).
