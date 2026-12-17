# A list index that a call returns by reference

```
@fieldwise_init
struct W(Copyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

def num(ref w: W) -> ref [w] Int:
    return w.n

def rd(w: W) -> Int:
    print("rd", w.n)
    return w.n

def main():
    var w = W(0)
    var u = W(3)
    var xs: List[Int] = [1]
    xs[num(w)] = rd(u)
    print("end")
```

The compiler destroys `w` once the index is read, before the value runs, and
prints `del 0`, `rd 3`, `del 3`. The specification destroys it after the
value: `rd 3`, `del 3`, `del 0`
([#1574](https://github.com/pmatos/mojo-grimoire/issues/1574)).
