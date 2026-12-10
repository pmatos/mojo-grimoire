# Subscripts of a struct with a setter and no getter

```
@fieldwise_init
struct S(Copyable):
    var n: Int
    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

@fieldwise_init
struct W(Copyable):
    var k: Int
    var s: S
    def __getitem__(self, i: Int) -> S:
        return self.s

def main():
    var w = W(1, S(2))
    w[0][0] = 5
```

The compiler reports a subscript of a struct that a getter returns, read
or assigned to, as `'S' has '__setitem__' but no '__getitem__' method`,
`missingMethod`. The specification reports `notAList`
([#198](https://github.com/pmatos/mojo-grimoire/issues/198),
[#310](https://github.com/pmatos/mojo-grimoire/issues/310)).
