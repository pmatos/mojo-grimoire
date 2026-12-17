## A handler that never runs

```
def main():
    var x: Int
    try:
        x = 1
    except:
        pass
    print(x)
```

Nothing in the `try` body can raise, so the compiler ignores the handler and
prints `1`. The specification takes the handler as a path on which `x` has no
value, and reports `uninitializedUse`
([#1570](https://github.com/pmatos/mojo-grimoire/issues/1570)).
