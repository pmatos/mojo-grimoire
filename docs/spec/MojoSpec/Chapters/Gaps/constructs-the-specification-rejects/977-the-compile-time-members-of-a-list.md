## The compile-time members of a list

```
def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs.__del__is_trivial)
```

The compiler's `List` has the compile-time members `T`, `IteratorType`,
`IteratorOwnedType`, `__copy_ctor_is_trivial`, `__move_ctor_is_trivial`
and `__del__is_trivial`, and prints `False`. The specification has none of
them, and rejects the program as `unknownAttribute`
([#977](https://github.com/pmatos/mojo-grimoire/issues/977)).
