# Methods of the type `List` as values

```
def main():
    _ = List.copy
```

The compiler accepts some methods of `List`, read through the type and not
called, such as `_ = List.copy` or `_ = List[Int].append`, and reports an
overloaded one, such as `List.pop`, as `ambiguousCall`
([#1597](https://github.com/pmatos/mojo-grimoire/issues/1597)). The
specification has no value for such a method, and reports `unknownAttribute`
after the type with its brackets. So it does for the methods of the other types with
parameters, where an assignment such as `Set.add = 1` is `immutablePlace` in the
compiler. The parameter `List[Int].T` is a type, so
`print(List[Int].T)` is `notPrintable` in the compiler and
`unknownAttribute` here, and `Set.T`, which nothing gives a value, is
`arityMismatch` in the compiler.
