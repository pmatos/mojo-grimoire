# An origin before a later struct's own errors

```
def f(r: R, x: Int) -> ref [x] Int:
    return x

struct R(Movable):
    var y: Int
    def __init__(out self, a: Int, a: Int):
        self.y = 1

def main():
    pass
```

The compiler reports the `read` $`\mathsf{Int}` in the origin,
`escapingReference`, before the errors of a struct that the signature
names and that is declared after it: a repeated parameter or an unknown
type in its last initializer, an initializer without `out self`, a field
declared twice, a destructor of the wrong shape, or a method's unknown
type. The specification reports the struct's error first. An error in an
earlier initializer, or two initializers of one signature, does not come
first in either
([#1031](https://github.com/pmatos/mojo-grimoire/issues/1031)).
