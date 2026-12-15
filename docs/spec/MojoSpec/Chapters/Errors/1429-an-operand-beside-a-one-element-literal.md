# The first error beside a literal of one element

```
struct C(Movable):
    var v: Int

    def __init__(out self):
        self.v = 1


struct G(Movable):
    var v: Int

    def __init__(out self):
        self.v = 1

    def __getitem__(self, var c: C) -> Int:
        return c.v

    def __setitem__(mut self, var c: C, v: Int):
        self.v = v


def main():
    var c = C()
    var g = G()
    var xs: List[Int] = [1]
    var x = 1
    xs += [[x], g[c]]
```

The compiler rejects the copy of `c`, `implicitCopy`. The specification
reports a `typeMismatch` of the literal's elements first. The order also
differs beside such a literal in an operation, as in `[g[f]] * g[c]`, and in
some literals that hold several errors, as in `xs * [g[f], g[c]]`, where
`f` is a function value that does not convert to the index
([#1429](https://github.com/pmatos/mojo-grimoire/issues/1429)).
