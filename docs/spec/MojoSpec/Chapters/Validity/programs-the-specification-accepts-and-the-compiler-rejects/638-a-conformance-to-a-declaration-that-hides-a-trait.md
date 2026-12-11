## A conformance to a declaration that hides a trait

```
struct Sized:
    var y: Int

struct S(Sized):
    var x: Int

def main():
    print(1)
```

A struct or a function of the program whose name is a trait of the
prelude hides that trait, so the compiler rejects a conformance to it:
"structs only conform to traits or trait compositions; remove the struct
type from the conformance list" for a struct, and "expected a type, not a
value" for a function. The specification still reads the name as the
prelude's trait and prints `1`
([#638](https://github.com/pmatos/mojo-grimoire/issues/638)).
