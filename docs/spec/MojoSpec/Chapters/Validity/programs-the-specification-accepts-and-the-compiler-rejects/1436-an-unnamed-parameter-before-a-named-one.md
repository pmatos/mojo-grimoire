## An unnamed parameter before a named one

```
def main():
    var f: def(Int, b: Int) thin -> Int
    print(1)
```

The specification accepts the type and the program prints `1`. The
compiler requires the unnamed parameter before `b` to be positional-only
([#1436](https://github.com/pmatos/mojo-grimoire/issues/1436)).
