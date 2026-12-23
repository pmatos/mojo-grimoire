## A trait whose requirements a struct lacks

```
struct S(Sized):
    var x: Int

def main():
    print(1)
```

The compiler rejects a struct that declares a trait of the prelude
without the methods the trait requires: "'S' does not implement all
requirements for 'Sized'", and so for `Absable`, `Boolable`, `Intable`,
`Iterator` and `Writer`. The specification checks the requirements of the
program's own traits and of `Comparable`, but not of these, and prints `1`
([#857](https://github.com/pmatos/mojo-grimoire/issues/857)).
