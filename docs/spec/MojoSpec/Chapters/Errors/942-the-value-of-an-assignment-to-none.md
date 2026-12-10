# The value of an assignment to `None`

```
def main():
    None = 1 + True
    print(1)
```

The compiler types the whole value of `None = e`, and of
`__is_run_in_comptime_interpreter = e`, before it reports the name. Here
it reports `noMatchingMethod`. The specification reports only a name of
`e` that names nothing in scope before the name, and reports
`immutablePlace` here. It also reads `None = None + e` as the augmented
`None += e`, which reports the name first, so `None = None + zz` is
`immutablePlace` where the compiler reports `unknownVariable`
([#942](https://github.com/pmatos/mojo-grimoire/issues/942)).
