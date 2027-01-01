## Decorators and targets in several files

```
import std.math as m
from std.sys import size_of


@align(size_of[Int]() * 2)
struct Counter:
    var n: Int

    def __init__(out self):
        self.n = 0


def main():
    var c = Counter()
    print(c.n, m.sqrt(4.0))
```

In a program of several files, or one that imports a module of the library as a whole,
the specification gives each declaration a name of its own. It does not do so for the names in the
argument of a decorator, nor for a call among the targets of `var (g(n), g(m)) = (3, 4)`: both are
`unknownVariable`. The compiler accepts them, and prints `0 2.0` here. The new names are
also what `get_function_name` gives, and hide that `__add__` cannot be a function at file scope
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
