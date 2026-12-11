## A trait whose requirements a struct lacks

```
struct S(Sized):
    var x: Int

def main():
    print(1)
```

The compiler rejects a struct that declares a trait of the prelude
without the methods the trait requires: "'S' does not implement all
requirements for 'Sized'", and so for `Absable`, `Boolable`, `Writer` and
the prelude's other traits with a requirement. The specification reads a
conformance only for its name and its copying mode, and prints `1`
([#857](https://github.com/pmatos/mojo-grimoire/issues/857)).
