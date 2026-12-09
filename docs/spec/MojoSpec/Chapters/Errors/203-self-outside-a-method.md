# Self outside a method

```
struct T(Movable):
    var xs: List[Self]
```

The compiler resolves `Self` in a field's type, and reports this cycle as
`recursiveStruct`, and `Self` outside a struct with an error of its own.
The specification reports `invalidType`
([#203](https://github.com/pmatos/mojo-grimoire/issues/203)).
