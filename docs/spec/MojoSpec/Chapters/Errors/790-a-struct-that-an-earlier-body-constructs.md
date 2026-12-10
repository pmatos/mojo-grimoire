# A struct that an earlier body constructs

```
def f():
    var r = R(1)
    print(nope)

@fieldwise_init
struct R(Movable):
    var x: Int
    var y: Nope

def main():
    pass
```

The compiler resolves the declaration of a struct where a body checked
before it first refers to it, and reports the unknown type of its field, or a
conformance that names no trait, `unknownVariable` at the struct, before
the rest of that body. The
specification resolves it at its place, and reports the construction
first, `noMatchingInit`
([#790](https://github.com/pmatos/mojo-grimoire/issues/790)).
