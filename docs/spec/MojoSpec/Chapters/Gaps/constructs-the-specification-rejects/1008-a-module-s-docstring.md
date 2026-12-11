## A module's docstring

```
"""Module doc."""

def main():
    print(1)
```

The compiler reads a string literal alone on the first line of a file as
the module's docstring, and prints `1`. The specification reads only
structs and functions at the top level of a file, and rejects the program
([#1008](https://github.com/pmatos/mojo-grimoire/issues/1008)).
