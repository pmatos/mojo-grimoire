# An inner literal index in an Int element's compound assignment

```
def main():
    var n: Int = 5
    n[[1, 2]][True] += 1
```

The compiler reports the outer index `True`, which is not an `Int`, as
`typeMismatch`. The specification checks every index of this assignment
at once, and reports the inner literal `[1, 2]`, which initializes no
`Int`, first: `noMatchingInit`. The same read, `print(n[[1, 2]][True])`,
is `typeMismatch` in both
([#822](https://github.com/pmatos/mojo-grimoire/issues/822)).
