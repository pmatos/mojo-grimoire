## A `pass` at the top level

```
pass

def main():
    print(1)
```

The compiler accepts a line of `pass` or `...` at the top level of a file,
and prints `1`. The specification reads only structs and functions there,
and rejects the program
([#1208](https://github.com/pmatos/mojo-grimoire/issues/1208)).
