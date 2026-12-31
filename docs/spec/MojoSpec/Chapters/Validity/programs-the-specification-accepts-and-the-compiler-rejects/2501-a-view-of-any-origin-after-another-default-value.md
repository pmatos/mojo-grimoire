## A view of any origin after another default value

```
def t() -> String:
    return "abc"


def f(a: Int, b: String = t(), c: StringSlice[ImmutAnyOrigin] = "lit"):
    print(a, b, c)


def main():
    f(1)
```

A literal does not convert to a view whose origin is `ImmutAnyOrigin`, so the compiler
rejects the declaration as `typeMismatch`. The specification does too where `c` is the only parameter with a
default value. Here it accepts the program and prints `1 abc lit`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
