# Overflow in local byte powers (D-0027, provisional)

```
def main():
    var x = Float8_e4m3fn(448)
    print(x ** 4, Float8_e4m3fn(0) ** -1)
```

The compiler prints `448.0 448.0` at `-O0` and `nan nan` at the default
level. The specified local powers give NaN twice, as do two explicit
squarings and division by positive zero. With the largest value and
positive zero of `Float8_e5m2`, the result is positive infinity twice. For
`Float8_e4m3fnuz` and `Float8_e5m2fnuz` it is NaN twice.

When the maximum and positive zero come from a list indexed in a
loop, both powers saturate to the maximum at every level. The
specification keeps that saturation. These are numerical rules.
The source forms are still a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
