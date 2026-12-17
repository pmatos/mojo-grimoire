# A late index through a getter and a setter

```
@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

def main():
    var g = G(0)
    var k = 7
    k[g[0]] += 1
    print(k)
```

The compiler calls the getter for the read and again for the write, and
prints `get`, `get`, `8`. The specification calls it once: `get`, `8`
([#1577](https://github.com/pmatos/mojo-grimoire/issues/1577)).
