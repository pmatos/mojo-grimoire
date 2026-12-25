# Methods of the type `List` as values

```
def main():
    _ = List.copy
```

The compiler accepts some methods of `List`, read through the type and not
called, such as `_ = List.copy` or `_ = List[Int].append`, and reports an
overloaded one, such as `List.pop`, as `ambiguousCall`
([#1036](https://github.com/pmatos/mojo-grimoire/issues/1036)). The
specification has no value for such a method, and reports `unknownAttribute`
after the type with its brackets. The parameter `List[Int].T` is a type, so
`print(List[Int].T)` is `notPrintable` in the compiler and
`unknownAttribute` here.
