# A place in a one-element literal beside a subscript read late

```
def main():
    var r = R()         # R declares __getitem__, __setitem__ and the method two
    var k = 1           # the getter adds one to its mut argument
    r.two([k], r[k])
```

The compiler reads `k` before it calls the getter, and prints `1 2`. The
specification reads it after the getter, and prints `2 2`. In a call of a
function, of `range` or of a method of a list both read it before the getter
([#1452](https://github.com/pmatos/mojo-grimoire/issues/1452)).
