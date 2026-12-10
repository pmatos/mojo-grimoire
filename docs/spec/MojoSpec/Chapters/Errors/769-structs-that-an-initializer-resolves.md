# Structs that an initializer's signature resolves

```
struct S(Movable):
    var v: Int

    def __init__(out self, x: List[Pair]):
        self.v = 1

def h():
    var b: Bool = 6
    print(b)

struct Pair(Movable):
    var halves: Array[Pair, 2]

def main():
    print(1)
```

The compiler resolves a struct's declaration when an initializer's
signature names a list of it, at the initializer's struct's place, and
reports `Pair`'s cycle, `recursiveStruct`, before `h`'s body. The
specification resolves `Pair` at its own place, after `h`, and reports
`typeMismatch`
([#769](https://github.com/pmatos/mojo-grimoire/issues/769)).
