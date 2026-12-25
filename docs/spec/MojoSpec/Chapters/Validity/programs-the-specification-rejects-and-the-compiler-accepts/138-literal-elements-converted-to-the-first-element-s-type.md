## Literal elements converted to the first element's type

```
def main():
    var a = List[Float64]([1.5, 2])
    print(a)
```

The compiler takes the element type of a literal argument of `List[T](…)`
from its first element, and converts the later elements to it: a number, a
nested list or an empty dictionary. `List([…])` without a type does the same.
The specification does this only for nested lists after a first element of the
type `T`, and rejects the other programs
([#138](https://github.com/pmatos/mojo-grimoire/issues/138)).
