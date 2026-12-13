# A struct reached through a function type

```
struct S(Movable):
    var v: Int

    def __init__(out self, x: def(List[Pair]) thin -> Int):
        self.v = 1

def h():
    var b: Bool = 6
    print(b)

struct Pair(Movable):
    var halves: Array[S, 2]

def main():
    print(1)
```

While resolving the initializer of `S`, the compiler follows the
parameter of the function type through `List` to `Pair`. The field
`halves` leads back to `S`, and the compiler reports `recursiveStruct`.
The specification stops at the function type and reports
`typeMismatch` in `h` first
([#1235](https://github.com/pmatos/mojo-grimoire/issues/1235)).
