## Subscripts with several indices

```
struct G(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int, j: Int) -> Int:
        return i * 10 + j


def main():
    var g = G()
    print(g[3, 5])
```

The compiler passes both indices of `g[3, 5]` to `__getitem__` and
prints `35`; the specification reads one index per subscript and
rejects the program
([#1386](https://github.com/pmatos/mojo-grimoire/issues/1386)).
