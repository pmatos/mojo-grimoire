# A subscript read of a struct with a bad setter

```
@fieldwise_init
struct Q(Copyable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        return self.n

    def __setitem__(mut self, i: Nope, v: Int):
        self.n = v

def main():
    var q = Q(1)
    print(q[0])
    var b: Bool = 6
```

The compiler resolves a subscript's setter after its getter even where
the subscript is only read, and reports "use of unknown declaration
'Nope'", `unknownVariable`. The specification resolves only the getter of
a read, as for `Q.__getitem__(q, 0)`, and reports `typeMismatch`
([#859](https://github.com/pmatos/mojo-grimoire/issues/859)).
