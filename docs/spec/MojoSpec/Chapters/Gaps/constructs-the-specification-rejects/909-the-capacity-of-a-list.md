## The capacity of a list

```
def main():
    var xs: List[Int] = [1, 2]
    xs.reserve(100)
    print(len(xs), xs.capacity())
```

The compiler's `List` has `capacity()` and `reserve(n)`, which read and
grow the storage it has allocated, and prints `2 100`. The specification
has no capacity of a list yet
([#909](https://github.com/pmatos/mojo-grimoire/issues/909)).
