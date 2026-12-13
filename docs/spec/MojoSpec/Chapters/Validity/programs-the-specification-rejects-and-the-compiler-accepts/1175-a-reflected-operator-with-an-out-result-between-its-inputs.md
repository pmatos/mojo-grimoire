## A reflected operator with an `out` result between its inputs

```
@fieldwise_init
struct T(Copyable):
    var n: Int

    def __radd__(self, out r: Int, a: Int):
        r = a

def main():
    var t = T(1)
    print(2 + t)
```

The compiler passes `2` to `a` and prints `2`. The specification chooses
the reflected method but exchanges its first two parameters, so the
inputs reach the wrong parameters and give `typeMismatch`. Both print
`2` for `t.__radd__(2)` or with `out r: Int` last
([#1175](https://github.com/pmatos/mojo-grimoire/issues/1175)).
