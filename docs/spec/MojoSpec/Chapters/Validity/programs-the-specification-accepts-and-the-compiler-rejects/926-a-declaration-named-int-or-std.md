## A declaration named `Int`, `std` or `Movable`

```
def Int() -> Int:
    return 3

def main():
    print(Int())
```

In the compiler a function named `Int` hides the prelude's `Int` in its
own signature, so `-> Int` refers to the function itself; a function or a
struct named `std` redefines the package; and a struct `Movable` that
conforms to `Movable` refers to itself. It rejects each. The specification
reads `Int` as the type and prints `3` here, and accepts the others
([#926](https://github.com/pmatos/mojo-grimoire/issues/926)).
