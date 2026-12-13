## Calls of prelude functions

```
def main():
    var x = 1
    deinit(x^)
    print(2)
```

The compiler calls the prelude function `deinit` and prints `2`.
The specification recognizes the name for assignment but has no
rule for calling that function. It rejects the call as
`unknownVariable`
([#1111](https://github.com/pmatos/mojo-grimoire/issues/1111)).
