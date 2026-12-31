## A number for a scalar with an open type

```
def f[dtype: DType](a: Scalar[dtype] = Int8(3)):
    print(a)


def main():
    f()
```

The default value has the type `Scalar[DType.int8]`, so the call `f()` takes `int8` for `dtype`,
and the compiler prints `3`. The specification compares the value with the
type of the parameter while `dtype` is still open, and rejects the program as `typeMismatch`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
