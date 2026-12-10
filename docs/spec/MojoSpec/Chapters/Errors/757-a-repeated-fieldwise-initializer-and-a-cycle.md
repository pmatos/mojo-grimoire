# A repeated fieldwise initializer and a cycle

```
@fieldwise_init
struct R(Movable):
    var a: Array[R, 2]
    def __init__(out self, var a: Array[R, 2]):
        self.a = a^

def main():
    pass
```

The compiler resolves the structs that a declaration's list and array
fields reach, and rejects a cycle of arrays there, before it reports an
initializer that repeats the one `@fieldwise_init` synthesizes. Here it
reports `recursiveStruct`, and the specification `duplicate`
([#757](https://github.com/pmatos/mojo-grimoire/issues/757)).
