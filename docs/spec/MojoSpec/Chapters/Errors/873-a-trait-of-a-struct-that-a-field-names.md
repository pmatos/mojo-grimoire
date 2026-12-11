# A trait of a struct that a field names

```
struct A(Copyable):
    var b: B
    var copy: Int


struct B(Nope, Copyable):
    var x: Int


def main():
    pass
```

The compiler checks the conformances of a struct that another struct's
field names as it resolves that other struct, field by field, and
reports `B`'s unknown trait, `unknownVariable` at `B`, before `A`'s
`copy` clash. The specification checks them at `B`'s place, and reports
the clash first, `duplicate`. The same holds for a struct that an
initializer's signature names, such as `def __init__(out self, s: B)` in
place of the field `b`
([#873](https://github.com/pmatos/mojo-grimoire/issues/873)).
