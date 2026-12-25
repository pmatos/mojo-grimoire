## A trait whose requirements a struct lacks

```
struct S(Indexer):
    var x: Int

def main():
    print(1)
```

The compiler rejects a struct that declares a trait of the prelude
without the methods the trait requires: "'S' does not implement all
requirements for 'Indexer'", and so for `Iterable`, `Iterator` and
`Writer`. The specification checks the requirements of the program's own
traits, of `Comparable`, `Sized`, `Boolable`, `Intable`, `Floatable`,
`Absable` and `Roundable`, but not of these, and prints `1`
([#1596](https://github.com/pmatos/mojo-grimoire/issues/1596)).
