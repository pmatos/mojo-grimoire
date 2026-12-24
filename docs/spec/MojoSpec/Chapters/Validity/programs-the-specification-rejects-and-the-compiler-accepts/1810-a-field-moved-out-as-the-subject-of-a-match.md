## A field moved out as the subject of a match

```
struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


@fieldwise_init
struct P:
    var t: T
    var u: T


def main():
    var p = P(T(1), T(2))
    match p.t^:
        case var a:
            print(a.n)
    print(p.u.n)
```

The compiler lets `a` take the field, and prints `1` and `2`. The
specification rejects the program as `partiallyDestroyed`
([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
