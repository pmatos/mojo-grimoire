# Operands that fit no operator

```
def main():
    var x = 1
    var s = S(1)        # S is a Movable struct with no methods
    var a = [2]
    print(x + s, a < x)
```

The compiler fails to convert the other operand, and reports
`typeMismatch`. The specification reports the struct, list or array
operand as an implicit copy first, `implicitCopy`
([#186](https://github.com/pmatos/mojo-grimoire/issues/186),
[#167](https://github.com/pmatos/mojo-grimoire/issues/167)). A condition
of `if` or `while` whose type has no `__bool__` is `missingMethod` in the
compiler, and `implicitCopy` or `typeMismatch` in the specification
([#195](https://github.com/pmatos/mojo-grimoire/issues/195)).
