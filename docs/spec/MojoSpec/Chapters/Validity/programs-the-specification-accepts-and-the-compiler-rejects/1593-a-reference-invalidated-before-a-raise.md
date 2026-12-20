## A reference invalidated before a raise

```
def main():
    var ys: List[Int] = [4, 6]
    ref r = ys[0]
    try:
        ys.append(1)
        raise Error("x")
    except:
        print(r)
```

The append invalidates `r` before the `try` body raises, and the
compiler rejects its use in the handler. The specification accepts it
and prints `4`
([#1593](https://github.com/pmatos/mojo-grimoire/issues/1593)).
