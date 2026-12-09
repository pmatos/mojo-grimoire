# Literal operands of comparisons

```
def main():
    var t = True
    var ys: List[List[Int]] = [[1], [2]]
    var al: Array[List[Int], 2] = [[1], [2]]
    print(t or ([[2], ys[0]] == al))
```

The compiler converts a literal operand of a comparison to the other
operand's type, and that conversion decides which error comes first; here
it is the implicit copy of `ys[0]`. The specification reports
`typeMismatch` ([#338](https://github.com/pmatos/mojo-grimoire/issues/338)).
A left literal that holds an inner literal of the wrong length where an
`Int` is expected is `noMatchingInit` in the compiler, and `typeMismatch`
or `invalidType` in the specification
([#328](https://github.com/pmatos/mojo-grimoire/issues/328)).
