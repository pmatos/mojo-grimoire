## A constant that names a function as a default value

```
def g(x: Int) -> Int:
    return x


comptime h = g


def f[X: Copyable & Deinitable](a: X = h):
    print(1)


def main():
    f()
```

The compiler takes the value of `h` for an `X` and prints `1`. The specification reads `h` as the function
`g` itself, which is no value of a type `X`, and rejects the declaration as `typeMismatch`. With
`a: X = g` both reject it
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
