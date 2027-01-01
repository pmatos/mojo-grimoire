## A Bool for a Scalar of any type

```
def f[dt: DType](v: Scalar[dt]):
    print(v)


def main():
    f(True)
```

A `Bool` tells that `dt` is `DType.bool`, and the compiler prints `True`. The specification takes a `dt` only from a number
or a vector, and rejects the call as `typeMismatch`, and that of an initializer as
`noMatchingInit`. For `v: SIMD[dt, n]` both reject `True`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
