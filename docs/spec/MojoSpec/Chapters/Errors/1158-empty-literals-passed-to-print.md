# Empty literals passed to print

```
def main():
    print([])
```

The compiler cannot infer the type of the arguments to `print` here or
in `print([[]])`, so the error is `typeMismatch`. In `print([1, []])`
the first element supplies the type `Int` and the empty literal fails
to initialize it, giving `noMatchingInit`. The specification reports
`invalidType` in all three cases
([#1158](https://github.com/pmatos/mojo-grimoire/issues/1158)).
