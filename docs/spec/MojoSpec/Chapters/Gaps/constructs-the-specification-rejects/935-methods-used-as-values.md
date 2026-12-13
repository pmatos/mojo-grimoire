## Methods used as values

```
struct P:
    var v: Int

    def __init__(out self):
        self.v = 0

    def m(self) -> Int:
        return 2

def main():
    var h = P.m
    print(1)
```

The compiler accepts a method of a struct used as a value, `S.m`, whose
type takes `self` first. The specification gives `S.m` no meaning and
rejects it as an unknown name
([#935](https://github.com/pmatos/mojo-grimoire/issues/935)).
