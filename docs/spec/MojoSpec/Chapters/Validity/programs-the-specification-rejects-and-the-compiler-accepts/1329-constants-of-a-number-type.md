## Constants of a number type

```
def main():
    print(Int8(0) and ([1] != [[1, 2, 3]]))
```

An integer literal that is converted to a number type by name, as in `Int8(0)`, `Int(1)`
and `Float32(1)`, is still a constant, and so are sums and comparisons of such
values, computed in the type: `Int8(-128) + Int8(-128)` is zero. The
compiler leaves out the operand that such a constant rules out, and prints `0` or
`False`. The specification takes only plain literals as constants, so the
wrong-length literal gives `noMatchingInit`, and a variable that has a value only
behind `if Int(1):` gives `uninitializedUse`
([#1329](https://github.com/pmatos/mojo-grimoire/issues/1329)).
