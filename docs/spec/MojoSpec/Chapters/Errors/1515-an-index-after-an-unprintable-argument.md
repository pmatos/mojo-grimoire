# An index after an unprintable argument

```
def main():
    var r = 5
    print(print(1), r[missing])
```

The compiler reports `unknownVariable` for the index `missing` before
it checks whether it can print the first argument. The specification
reports `notPrintable` for the result of `print(1)`. The same difference
occurs when reading the integer lane of an array or list element, as in
`xs[0][missing]`
([#1515](https://github.com/pmatos/mojo-grimoire/issues/1515)).
