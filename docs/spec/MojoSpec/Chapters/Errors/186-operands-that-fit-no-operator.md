# Operands that fit no operator

```
def main():
    var x = 1
    var s = S(1)        # S is a Movable struct with no methods
    print(x + s)
```

The compiler fails to convert the other operand, and reports
`typeMismatch`. The specification reports the struct as an implicit copy
first, `implicitCopy`. A list or an array in place of `s` gives the same two
errors
([#186](https://github.com/pmatos/mojo-grimoire/issues/186)).
