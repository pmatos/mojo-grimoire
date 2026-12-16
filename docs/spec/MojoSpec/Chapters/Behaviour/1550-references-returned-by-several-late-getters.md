# References returned by several late getters

```
struct W(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(mut self, i: Int) -> ref[self] Int:
        self.n += 1
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        pass

def main():
    var w = W(1)
    print(w[0] + w[0])
```

The compiler calls both getters before it reads what they refer to, and
prints `6`. The specification reads the first reference before the second
call, and prints `5`. The operands of a call, of `print`, of a literal and
of a `@fieldwise_init` construction behave the same. The two agree when
each value is copied into a `var` parameter, or into a literal whose type
is declared
([#1550](https://github.com/pmatos/mojo-grimoire/issues/1550)).
