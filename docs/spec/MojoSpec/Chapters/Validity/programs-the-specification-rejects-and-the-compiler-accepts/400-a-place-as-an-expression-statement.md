## A place as an expression statement

```
def main():
    var a = M(1)        # M is Movable
    a
    print(a.n)
```

The compiler reads the place without copying it, warns that the value is
unused, and runs. The specification copies it, and rejects the statement
as `implicitCopy` ([#400](https://github.com/pmatos/mojo-grimoire/issues/400)).
