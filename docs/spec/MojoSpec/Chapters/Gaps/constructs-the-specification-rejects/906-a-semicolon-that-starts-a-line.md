## A `;` that starts a line

```
def main():
    print(1)
    ; print(2)
```

The compiler takes a `;` at the start of a line as the end of the simple
statement on the line before, and prints `1` and `2`. The specification
reads a `;` only after a statement on the same line, and rejects the
program
([#906](https://github.com/pmatos/mojo-grimoire/issues/906)).
