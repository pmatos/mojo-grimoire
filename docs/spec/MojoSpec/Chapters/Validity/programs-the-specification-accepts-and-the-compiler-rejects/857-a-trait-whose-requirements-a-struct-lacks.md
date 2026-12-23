## A trait whose requirements a struct lacks

```
struct S(Absable):
    var x: Int

def main():
    print(1)
```

The compiler rejects a struct that declares a trait of the prelude
without the methods the trait requires: "'S' does not implement all
requirements for 'Absable'", and so for `Boolable`, `Intable`,
`Floatable`, `Indexer`, `Roundable`, `Iterable`, `Iterator` and `Writer`.
The specification checks the requirements of the program's own traits,
of `Comparable` and of `Sized`, but not of these, and prints `1`
([#1596](https://github.com/pmatos/mojo-grimoire/issues/1596)).
