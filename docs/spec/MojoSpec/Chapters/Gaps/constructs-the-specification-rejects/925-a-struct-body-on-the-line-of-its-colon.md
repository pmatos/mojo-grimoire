## A struct's body on the line of its `:`

```
struct S: pass

def main():
    print(1)
```

The compiler reads a struct's body on the line of its `:`, as it does a
function's, and prints `1`. The specification requires the members on the
lines after the `:`, and rejects the program
([#925](https://github.com/pmatos/mojo-grimoire/issues/925)).
