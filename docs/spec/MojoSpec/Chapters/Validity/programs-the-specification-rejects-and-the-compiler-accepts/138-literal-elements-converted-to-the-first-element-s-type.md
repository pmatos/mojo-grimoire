## Literal elements converted to the first element's type

```
def main():
    var ys: List[Int] = [1, 2]
    var a = List[List[Int]]([ys.copy(), [3]])
    print(a)
```

The compiler takes the element type of a literal argument of `List[T](…)`
from its first element, and converts later literal elements to it. The
specification rejects the program
([#138](https://github.com/pmatos/mojo-grimoire/issues/138)).
