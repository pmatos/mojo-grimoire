## A trait whose requirements a struct lacks

```
struct S(ReversibleRange):
    var x: Int

def main():
    print(1)
```

The compiler rejects a struct that declares a trait of the prelude
without the members the trait requires: "'S' does not implement all
requirements for 'ReversibleRange'". The specification checks this for
every other trait of the prelude, but not for this one, and prints `1`
([#1596](https://github.com/pmatos/mojo-grimoire/issues/1596)).
