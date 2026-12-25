# Fields of a type with parameters

```
def main():
    Dict.x = 1
    print(1)
```

The compiler reports a field that a type of the library does not have, read or
assigned on the name of the type, as `unknownAttribute`, also when the type takes
parameters and the program gives none. The specification reports `unknownVariable`
for `Dict`, `Set`, `Span`, `Pointer`, `Variant`, `Tuple`, `StaticTuple`,
`StringSpan`, `Counter`, `Deque`, `Atomic`, `OwnedPointer` and `ArcPointer`, and
`unknownAttribute` for the other types
([#1597](https://github.com/pmatos/mojo-grimoire/issues/1597)).
