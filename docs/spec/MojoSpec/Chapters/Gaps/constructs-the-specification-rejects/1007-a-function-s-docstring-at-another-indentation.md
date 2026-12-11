## A function's docstring at another indentation

```
def f():
        """Doc."""
    print(1)

def main():
    f()
```

The compiler reads a function's or a method's docstring at any column
right of the `def`, and the next line sets the body's indentation, and
prints `1`. It also reads a docstring on the line of the `:` followed by
the body on deeper lines. The specification reads a docstring only at
the body's indentation, and rejects both
([#1007](https://github.com/pmatos/mojo-grimoire/issues/1007)).
