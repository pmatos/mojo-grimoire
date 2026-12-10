## A variable named `None`

```
def main():
    var None = 1
    print(None)
```

The compiler rejects a `var` declaration named `None` or
`__is_run_in_comptime_interpreter`: "'var' patterns are only valid on the
left side of an assignment". The specification declares the variable, and
prints `1` here
([#921](https://github.com/pmatos/mojo-grimoire/issues/921)).
