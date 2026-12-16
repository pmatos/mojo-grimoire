# A bad argument before a reference binding

```
def count(n: Int) -> Int:
    return n + 1


def main():
    var r = True
    ref x = count(r)
    print(x)
```

The compiler reports `typeMismatch` because `count` expects an `Int`.
The specification reports `notAReference` for the binding first. This
also happens with a range argument, including when the declaration and
call use the name `len`. With `var x` both report `typeMismatch`
([#1544](https://github.com/pmatos/mojo-grimoire/issues/1544)).
