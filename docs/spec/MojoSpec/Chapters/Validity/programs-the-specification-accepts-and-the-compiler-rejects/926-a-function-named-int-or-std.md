## A function named `Int` or `std`

```
def Int() -> Int:
    return 3

def main():
    print(Int())
```

In the compiler a function named `Int` hides the prelude's `Int` in its
own signature, so `-> Int` refers to the function itself, and a function
named `std` redefines the package; it rejects both. The specification
reads `Int` as the type, and prints `3` here
([#926](https://github.com/pmatos/mojo-grimoire/issues/926)).
