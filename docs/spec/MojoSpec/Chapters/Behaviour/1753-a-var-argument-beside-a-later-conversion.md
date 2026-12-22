# A var argument beside a later conversion

```
struct D(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy")
        self.n = copy.n


struct C:
    @implicit
    def __init__(out self, n: Int):
        print("convert")


def f(var d: D, c: C):
    pass


def main():
    var d = D(1)
    f(d, 2)
    print(d.n)
```

The compiler copies `d` for the `var` parameter before it converts `2`, in
the order of the parameters, and prints `copy`, `convert` and `1`. The
specification runs every conversion before it copies an argument, and prints
`convert` first ([#1753](https://github.com/pmatos/mojo-grimoire/issues/1753)).
