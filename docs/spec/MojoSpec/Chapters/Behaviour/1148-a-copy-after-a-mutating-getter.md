# A copy after a mutating getter

```
def gv(k: Int, var w: W) -> Int:
    return w.n + k

def main():
    var y = W(7)
    print(gv(y[0], y))
```

Suppose `W` declares a setter and its getter adds 10 to `self.n`
and returns the new value. The compiler runs the getter before
copying `y`, so the sum is 34. The specification takes the copy
first, so the sum is 24. A copy into a struct field in a
`@fieldwise_init` construction has the same gap
([#1148](https://github.com/pmatos/mojo-grimoire/issues/1148)).
