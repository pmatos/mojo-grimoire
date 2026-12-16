# A move in a late index after a literal

```
def main():
    var a = A(1)        # __getitem__(self, var c: C), and a setter
    var c = C(11)
    print([c.n, 1], a[c^])
```

The compiler builds the literal before the getter takes `c`, and prints
`[11, 1] 11`. The specification rejects the program, with
`uninitializedUse`, as if `c` were moved first
([#1541](https://github.com/pmatos/mojo-grimoire/issues/1541)).
