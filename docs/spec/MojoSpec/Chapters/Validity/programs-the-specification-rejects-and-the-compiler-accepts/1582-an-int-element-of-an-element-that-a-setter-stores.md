## An Int element of an element that a setter stores

```
struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 7

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def main():
    var s = S()
    s[0][0] += 5
    print(s.a)
```

The compiler reads `s[0]` through the getter as a temporary, changes its
element `[0]`, and stores the temporary back through the setter, reading
the index of `s` after the value: `sget 0`, `sget 0`, `sset 0 12`, `12`.
The specification does not yet store into an element of such a
temporary, and rejects the subscript as `notAList`
([#1582](https://github.com/pmatos/mojo-grimoire/issues/1582)).
