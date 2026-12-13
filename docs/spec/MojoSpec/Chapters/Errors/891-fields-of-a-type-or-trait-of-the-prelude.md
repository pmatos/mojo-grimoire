# Fields of a type or trait of the prelude

```
def main():
    Sized.x = 1
    print(1)
```

The compiler reports a field that a type or a trait of the prelude does
not have, read or assigned, such as `Sized.x = 1`, `Int.x = 1` or
`print(Sized.x)`, as `unknownAttribute`. The specification reports `unknownVariable`, but for
a field of `List`
([#891](https://github.com/pmatos/mojo-grimoire/issues/891)).
