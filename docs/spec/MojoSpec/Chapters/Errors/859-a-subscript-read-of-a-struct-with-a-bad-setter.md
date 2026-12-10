# A subscript read of a struct with a bad setter, and methods called by name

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

The same holds the other way for a method that an operator, a subscript
or the call of a value looks up, called by name. With
`def __add__(self, a: Int, a: Int) -> Int` in `S`, the compiler reports
`print(S.__add__(s, zz))` as "invalid redefinition of 'a'", `duplicate`,
and so `Q.__getitem__(zz, 0)` and `C.__call__(c, zz, 1)` with such a
getter or `__call__`. The specification types the operands first, as for
`s + zz`, `zz[0]` and `c(zz, 1)`, and reports `unknownVariable`.
