## A Bool as the default value of a Scalar

```
def f(b: Scalar[DType.bool] = True):
    print(b)


def main():
    f()
```

The compiler prints `True`. The specification rejects the declaration as `typeMismatch`. The same holds for
`b: Scalar[dt] = True` where `dt` is `DType.bool`, in a function or an initializer. A variable of this type takes
the value in both
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
