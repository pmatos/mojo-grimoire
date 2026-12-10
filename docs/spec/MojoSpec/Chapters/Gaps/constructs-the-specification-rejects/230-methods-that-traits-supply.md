## Methods that traits supply

```
struct T(Sized, Movable):
    var a: Int
    def __init__(out self):
        self.a = 2
    def __len__(self) -> Int:
        return self.a

def main():
    var t = T()
    print(len(t))
```

The compiler calls `__len__` and prints `2`; the specification rejects the
program with `noMatchingInit`, since it does not read the conformance to
`Sized` ([#230](https://github.com/pmatos/mojo-grimoire/issues/230)). The
same holds for the comparison methods that `Equatable` and `Comparable`
supply ([#194](https://github.com/pmatos/mojo-grimoire/issues/194)). A
conformance to a trait that does not exist is accepted, where the compiler
reports `unknownVariable`
([#435](https://github.com/pmatos/mojo-grimoire/issues/435)).
