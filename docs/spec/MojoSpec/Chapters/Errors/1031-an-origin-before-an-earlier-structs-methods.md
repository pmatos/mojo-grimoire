# An origin before the methods of an earlier struct

```
struct R(Movable):
    var y: Int

    def __init__(out self):
        self.y = 1

    def m(self, q: Nope):
        pass

def f(x: Int) -> ref [x] Int:
    return x

def main():
    pass
```

The compiler reports the `read` $`\mathsf{Int}` in the origin of `f`,
`escapingReference`, before an error in the signature of a method of a
struct declared before `f`: an unknown type, a repeated parameter or an
origin that names no parameter. The specification reports the method's
error first. When the struct is declared after `f`, both report the
origin first
([#1031](https://github.com/pmatos/mojo-grimoire/issues/1031)).
