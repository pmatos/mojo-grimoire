# Conformances to `List` and to the struct itself

```
struct S(List):
    var x: Int

def main():
    pass
```

The compiler rejects a conformance to the name `List` because it "is not
concrete, use '[]' to bind missing parameters": `invalidType`. The
specification reports `unknownVariable`. A struct that names itself, `struct S(S)`, is
`recursiveStruct` in the compiler, and `traitConformance` in the
specification, as is a conformance to any other struct
([#638](https://github.com/pmatos/mojo-grimoire/issues/638)).
