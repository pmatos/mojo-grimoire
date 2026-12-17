# A list as the index of an assigned Int element

```
def main():
    var k = 7
    var xs: List[Int] = [0, 0]
    k[xs] = 1
```

The compiler reports `typeMismatch` on `xs`. The specification reports
`implicitCopy`. The same gap occurs with `k[xs] += 1`, with an array as
the index, and with a list literal that holds a list. When `k[xs]` is
read, both report `typeMismatch`
([#1565](https://github.com/pmatos/mojo-grimoire/issues/1565)).
