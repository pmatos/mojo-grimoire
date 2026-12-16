# Rounding products in Float64 powers (D-0026, provisional)

```
def main():
    var xs = [Float64(2.610895914032238), Float64(1.0)]
    for i in range(len(xs)):
        print(xs[i] ** 0.5)
```

The compiler prints `1.6158266967816315` first at `-O0` and
`1.6158266967816313` at the default level. Both print `1.0` second.
With the same base written directly as a literal, both give the higher
result. The specified power rounds two products in its logarithm before
adding them. That gives `1.6158266967816315` in both forms.
The power operation is defined separately from the source program,
whose floating literals are still a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
