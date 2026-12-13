## A list literal that moves a place holding its destination

```
struct X(Copyable):
    var xs: List[X]

    def __init__(out self):
        self.xs = List[X]()

    def __deinit__(deinit self):
        pass


def main():
    var x = X()
    x.xs.append(X())
    if False:
        x.xs[0].xs = [x^]
    print(1)
```

The compiler rejects the assignment: the literal builds its list inside
an element of `x`, which `x^` moves. The specification accepts it, and
without the `if` its run gets stuck
([#1303](https://github.com/pmatos/mojo-grimoire/issues/1303)).
