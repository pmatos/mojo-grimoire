# Uses of the type `List` without a plain field

```
def main():
    print(List[Int].x)
```

The type `List`, written without a missing field, has uses that the
specification reads as syntax errors. The compiler reports a field that
`List[Int]` lacks as `unknownAttribute`, an assignment to `List` as
`immutablePlace` and `print(List)` as `notPrintable`
([#1246](https://github.com/pmatos/mojo-grimoire/issues/1246)). It accepts
some reads of a member of `List`, such as `_ = List.copy`, and rejects
others
([#1036](https://github.com/pmatos/mojo-grimoire/issues/1036)).
