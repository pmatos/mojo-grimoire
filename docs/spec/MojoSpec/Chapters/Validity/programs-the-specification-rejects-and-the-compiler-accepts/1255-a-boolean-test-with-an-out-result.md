## A Boolean test with an out result

```
@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(self, out r: Bool):
        print("bool", self.n)
        r = self.n != 0


def main():
    var a = T(0)
    var b = T(2)
    var c = a or b
    var d = b and a
    print(c.n, d.n)
```

The compiler uses the `Bool` returned through `r`. It prints `bool 0`,
`bool 2` and `2 0` on successive lines. The specification rejects
the test with `missingMethod`. With `def __bool__(self) -> Bool` and
`return self.n != 0` in place of the assignment, both give the
three lines above ([#1255](https://github.com/pmatos/mojo-grimoire/issues/1255)).
