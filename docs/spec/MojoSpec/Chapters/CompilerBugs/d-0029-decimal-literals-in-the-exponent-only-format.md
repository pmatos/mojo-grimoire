# Decimal literals in the exponent-only format (D-0029, provisional)

```
def main():
    var x = Float8_e8m0fnu(1.0)
    print(x)
```

The compiler printed `2**65` at the default level and `2**1` at `-O0`.
An assignment to a variable declared as `Float8_e8m0fnu` also gave
different exponents. Converting `1.0` to `Float32` first preserved the
value in every build. The specified decimal conversion uses this
intermediate value, giving `2**0`. The numerical rule is defined
separately from the source program, whose floating literal is still
a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
