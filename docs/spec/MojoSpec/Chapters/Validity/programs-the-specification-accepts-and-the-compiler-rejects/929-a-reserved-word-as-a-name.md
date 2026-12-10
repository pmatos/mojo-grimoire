## A reserved word as a name

```
def main():
    var class = 1
    print(class)
```

The compiler reserves words such as `class`, `__extension`, `case` and
`match`, and a variable or a function named by one is a syntax error. The
specification reads them as names, and prints `1`
([#929](https://github.com/pmatos/mojo-grimoire/issues/929)).
