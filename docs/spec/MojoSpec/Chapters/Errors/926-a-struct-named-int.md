# A struct named `Int`

```
@fieldwise_init
struct Int(Movable):
    var x: Int

def main():
    print(1)
```

The compiler reports that `Int` already has a fieldwise initializer,
`duplicate`, as the prelude's `Int` declares one. The specification reads
the field's type as the struct itself and reports `recursiveStruct`
([#926](https://github.com/pmatos/mojo-grimoire/issues/926)).
