## The compile-time members of an array

```
def main():
    var a = [1, 2]
    print(a.__del__is_trivial, a.__copy_ctor_is_trivial, a.length)
```

The compiler's `Array` has compile-time members that a value reaches as
fields: its size `length`, the `Bool`s `__del__is_trivial`,
`__copy_ctor_is_trivial` and `__move_ctor_is_trivial`, and the types `T`,
`type`, `device_type`, `IteratorType` and `IteratorOwnedType`. It prints
`True True 2`; the specification rejects each as an unknown attribute
([#982](https://github.com/pmatos/mojo-grimoire/issues/982)).
