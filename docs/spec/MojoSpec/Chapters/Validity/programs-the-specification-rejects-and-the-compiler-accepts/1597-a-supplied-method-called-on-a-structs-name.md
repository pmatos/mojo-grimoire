## A supplied method called on a struct's name

```
struct S(Copyable):
    var x: Int

    def __init__(out self):
        self.x = 1


def main():
    var s = S()
    var a = S.copy(s)
    print(a.x)
```

The compiler accepts a call, on a struct's name, of a method that the
struct has without declaring it, such as `S.copy(s)` with the `copy` that
`Copyable` supplies. The program prints 1. The specification rejects it as
`unknownAttribute`. It rejects `S.__init__()`, which the compiler accepts
too, for the same reason
([#1597](https://github.com/pmatos/mojo-grimoire/issues/1597)).
