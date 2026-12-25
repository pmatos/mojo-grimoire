# Fields of a generic type of the prelude

```
def main():
    Dict.x = 1
    print(1)
```

The compiler reports a field that a generic type of the prelude does not
have, read or assigned, such as `Dict.x = 1` or `print(Span.x)`, as
`unknownAttribute`. The specification does so for `List`, for a type without
parameters and for a trait, and reports `unknownVariable` for the other
generic types
([#891](https://github.com/pmatos/mojo-grimoire/issues/891)).
