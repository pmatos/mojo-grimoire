# An index type error after an out-of-range Int index

```
def main():
    var n: Int = 5
    n[1][True] += 1
    print(n)
```

The compiler reports `typeMismatch` on `True`. The specification
reports `notAList` at the inner subscript first. The same gap occurs
with `n[1][True] = n[1][True] + 1`. On a read or a simple assignment
of `1`, both report `typeMismatch`. The separate bounds rule for an
`Int` (D-0009) applies at instantiation, after typing
([#1240](https://github.com/pmatos/mojo-grimoire/issues/1240)).
