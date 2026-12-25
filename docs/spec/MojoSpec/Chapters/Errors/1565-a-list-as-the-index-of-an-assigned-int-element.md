# A list as the index of an assigned Int element

```
def main():
    var k = 7
    var xs: List[Int] = [0, 0]
    k[[xs]] = 1
```

The compiler reports `typeMismatch` on the literal `[xs]`. The specification
reports the implicit copy of `xs` first, `implicitCopy`. A list or an array
alone as the index, `k[xs] = 1`, is `typeMismatch` in both
([#1565](https://github.com/pmatos/mojo-grimoire/issues/1565)).
