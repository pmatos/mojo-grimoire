# Uses of the type `List` without a plain field

```
def main():
    print(List)
```

The type `List`, written without its elements, has uses that the
specification reads as syntax errors. The compiler reports an assignment to
`List` as `immutablePlace` and `print(List)` as `notPrintable`
([#1246](https://github.com/pmatos/mojo-grimoire/issues/1246)). It accepts
some reads of a method of `List`, such as `_ = List.copy`, and rejects
others
([#1597](https://github.com/pmatos/mojo-grimoire/issues/1597)).
