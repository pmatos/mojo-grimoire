# A getter passed `mut` as the index of another

```
def main():
    var m = M()         # M and SL declare __getitem__ and __setitem__
    var sl = SL()
    two(m[sl[0]], 7)    # m's getter takes sl[0] mut
    print(sl.l)
```

The getter of `m` takes its index `mut`, so `sl[0]` is a temporary that
the compiler stores back through the setter of `SL` once the getter of
`m` has run, before `two` runs: it prints `slset [0, 1]`, then `0 7`
and `[0, 1]`. The specification never stores the temporary back, so it
prints `0 7` and `[0]`
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
