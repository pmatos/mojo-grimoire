# An unpacked parameter among overloads

```
def g(a: Int):
    print("one")


def g(*a: Int):
    print("many")


def f(*xs: Int):
    g(*xs)


def main():
    f(1)
```

The compiler gives `*xs` only to a parameter `*a`, and prints `many`. The
specification reads `*xs` as its elements, here a single one, and prints `one`
([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)).
