## A module's docstring

```
"""Module doc."""

def main():
    print(1)
```

The compiler reads a string literal alone on the first line of a file as
the module's docstring, and prints `1`. The specification does not
read one, and rejects the program
([#1008](https://github.com/pmatos/mojo-grimoire/issues/1008)).
