# An owner that dies in a nested index

```
def main():
    var d = D()         # its destructor prints "del D"
    var n = 5
    var t = S()         # its getter prints "sget" and its index, gives 0
    n[t[d.v]][0] = 3
    print(n)
```

The compiler reads `n[t[d.v]]` as a temporary, and calls the getter of
`t` again to store it back. `d` dies once its field is read, before that
second call: `sget 0`, `del D`, `sget 0`, `3`. The specification keeps
`d` until the element is stored back: `sget 0`, `sget 0`, `del D`, `3`.
With one level, `n[t[d.v]] = 3`, the two agree
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
