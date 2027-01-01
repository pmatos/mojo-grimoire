## The type of a subscript with several indices

```
struct Grid(Copyable):
    var data: List[Int]
    def __init__(out self):
        self.data = [1]
    def __getitem__(self, r: Int, c: Int) -> Int:
        return self.data[r + c]

def main():
    var g = Grid()
    var t: type_of(g[0, 0]) = 2
    print(t + g[0, 0])
```

The compiler prints `3`. The specification takes `g[0, 0]` in `type_of` for a type with arguments and rejects it. It
also rejects `type_of(Int(self))` in the signature of `__int__`, and the same for `len(self)` in `__len__` and
`Bool(self)` in `__bool__`, where the compiler knows the type without the method
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
