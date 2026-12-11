## A function body that holds only its docstring

```
def f():
    """Doc."""

def main():
    f()
    print(1)
```

The compiler takes the docstring as no statement, so the body of `f` is
empty, and rejects the program: "body must not be empty". The
specification skips the docstring, reads an empty body, and prints `1`
([#980](https://github.com/pmatos/mojo-grimoire/issues/980)).
