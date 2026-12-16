# A type as an index

```
def main():
    var r = range(5)
    print(r[Int])
```

The compiler resolves `Int` to a type and reports `typeMismatch` when the
getter requires an index. The specification looks for a variable named
`Int` and reports `unknownVariable`. This also happens with `Bool` or the
name of a declared struct as the index. For an integer receiver the
compiler gives the same error as for a range. For an array or a list it
reports `noMatchingMethod` instead
([#1514](https://github.com/pmatos/mojo-grimoire/issues/1514)).
