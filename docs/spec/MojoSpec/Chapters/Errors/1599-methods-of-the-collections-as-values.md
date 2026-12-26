# Methods of the collections as values

```
from std.collections import Set

def main():
    Set.add = 1
```

Nothing assigns to a method, so this is `immutablePlace` in the compiler. The
specification knows the methods of `List` and `Array` as values, and not those of
the other types with parameters
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)). It reports
`unknownAttribute` for `Set.add = 1`, and also for `_ = Dict[Int, Int].keys`, which
the compiler accepts.
