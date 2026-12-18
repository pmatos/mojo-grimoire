# Inner indices of an assigned Int element

```
def main():
    var k = 1
    var n = 7
    var z = Z()         # its getter adds 1 to k, prints it and gives 0
    n[z[k]][0] = bump(k)    # bump adds 1 to k, prints it, gives k * 100
    print(n)
```

The compiler reads `n[z[k]]` as a temporary that the setter of `[0]`
changes: it calls the getter of `z` after `bump`, and again to store the
temporary back, and prints `bump 2`, `zget 3`, `zget 4`, `200`. The
specification reads the inner index before the value, once: `zget 2`,
`bump 3`, `300`. With `+=`, the compiler calls the getter of `z` three
times, after `bump`. The specification checks that the value does not
invalidate a place the inner index is read from
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
