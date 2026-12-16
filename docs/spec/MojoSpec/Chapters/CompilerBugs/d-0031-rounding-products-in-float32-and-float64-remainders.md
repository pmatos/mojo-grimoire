# Rounding products in Float32 and Float64 remainders (D-0031, provisional)

```
def main():
    for i in range(1,4):
        var x = Float64(i)
        var y = Float64(0.1)
        print(x % y)
```

The compiler prints three zeros at `-O0` and three negative values by
default, starting with `-5.551115123125783e-17`. Changing both types to
`Float32` gives the same pattern with first value `-1.4901161e-08`.

The specified remainder rounds the product of the truncated quotient
and divisor before subtraction. That product equals `x` here, so all
three results are `0.0`. This also avoids adding a negative divisor to
a spurious nonzero difference when the signs differ. The numerical
rule is defined separately from the source program, whose floating
literal is still a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
