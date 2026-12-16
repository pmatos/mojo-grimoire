# Subnormal values in BFloat16 powers (D-0028, provisional)

```
def main():
    var x = BFloat16(5.877471754111438e-39)
    print(x ** 1, x ** -1, x * 1.0, 1.0 / x)
```

At `-O0` the compiler prints `0.0 inf 5.877472e-39 1.7014118e+38`.
At the default level both pairs are `5.877472e-39 1.7014118e+38`.
The specified powers retain the subnormal value and give the same
finite results as the explicit arithmetic.

```
def main():
    var xs = [BFloat16(-5.877471754111438e-39), BFloat16(1.0)]
    for i in range(len(xs)):
        print(xs[i] ** 0.5)
```

The first result is `inf` at `-O0` and `nan` at the default level.
The negative subnormal is less than zero, so the specified power
gives NaN. Both give `1.0` second. These are numerical
rules. The source forms are still a [gap](https://github.com/pmatos/mojo-grimoire/issues/1028).
