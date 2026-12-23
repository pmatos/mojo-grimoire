# A field read in one branch and assigned in the other

```
@fieldwise_init
struct W(Copyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

@fieldwise_init
struct D(Movable):
    var w: W
    var k: Int

def f(c: Bool):
    var d = D(W(0), 2)
    var k: List[Int] = [1]
    if c:
        k[0] += d.w.n
    else:
        d.w = W(3)
    print(k[0])

def main():
    f(True)
```

The compiler destroys the field after its last use in the first branch, and
prints `del 0` and `1`. The specification destroys it twice on that path,
and gets stuck after `del 0`. With `k` an `Int` in place of the list, the
two agree
([#1573](https://github.com/pmatos/mojo-grimoire/issues/1573)).
