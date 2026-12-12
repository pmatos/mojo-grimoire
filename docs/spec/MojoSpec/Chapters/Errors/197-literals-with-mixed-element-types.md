# Literals with mixed element types

```
def main():
    print([1, True])
```

The compiler reports "could not infer type of parameter pack" for
`print([1, True])`. The specification reports `typeMismatch`
([#197](https://github.com/pmatos/mojo-grimoire/issues/197)).
