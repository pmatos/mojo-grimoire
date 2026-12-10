# Conformances that are not traits

```
struct Nope:
    pass


struct S(Nope):
    var x: Int
```

The compiler rejects a conformance that names a declaration which is not a
trait: "structs only conform to traits or trait compositions; remove the
struct type from the conformance list" for a struct, "expected a type, not
a value" for a function, and other messages for the prelude's
parametric types and overloaded functions. None of them has a class; the
specification reports `unknownVariable`, as it does for a name that is no
declaration, unless the declaration is the program's and has the name of
a prelude trait, which the specification reads as the trait and accepts.
A struct that names itself, `struct S(S)`, is
`recursiveStruct` in the compiler, and `unknownVariable` here
([#638](https://github.com/pmatos/mojo-grimoire/issues/638)).
