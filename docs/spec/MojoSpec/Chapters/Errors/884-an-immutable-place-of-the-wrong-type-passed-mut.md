# An immutable place of the wrong type passed mut

```
def mu(mut a: Int):
    a += 1

def g(b: Bool):
    mu(b)

def main():
    g(True)
```

The compiler reports that the value passed to the `mut` parameter must be
mutable before it compares the types: `immutablePlace`. The specification
reports the misfit, `typeMismatch`, for an immutable parameter of the
wrong type and for a field of one
([#884](https://github.com/pmatos/mojo-grimoire/issues/884)).
