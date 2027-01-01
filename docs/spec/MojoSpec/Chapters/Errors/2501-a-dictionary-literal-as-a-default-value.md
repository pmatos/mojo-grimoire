# A dictionary literal as a default value

```
def f[X: Copyable & Writable & Deinitable](a: Dict[String, X] = {"a": 1}):
    print(1)


def main():
    print(2)
```

Nothing says that `1` is an `X`, so both reject the declaration. The compiler looks for an initializer of
`Dict[String, X]` and reports `noMatchingInit`. The specification compares the values in the braces with `X` first and
reports `typeMismatch`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
