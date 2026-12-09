## `p^` passed to a `read` parameter

```
def rd(s: S) -> Int:
    return s.k

def main():
    var s = S(7)
    print(rd(s^))
    print(s.k)
```

The compiler borrows `s` for a `read` parameter, warns that the transfer
has no effect, and prints `7` twice. The specification moves `s`, and
rejects the last line as `uninitializedUse`
([#84](https://github.com/pmatos/mojo-grimoire/issues/84)).
