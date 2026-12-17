# The holder of an assigned element and an argument

```
@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)

def cat(a: W) -> W:
    return W(0, 9)

def f(var a: W, var ws: List[W]):
    ws[0] = cat(a)
    print("end")

def main():
    f(W(0, 1), [W(0, 3), W(0, 4)])
```

Both parameters die at the assignment. The compiler destroys `ws` first, and
prints `del 3`, `del 9`, `del 4`, `del 1`. The specification destroys `a`
first: `del 3`, `del 1`, `del 9`, `del 4`
([#1576](https://github.com/pmatos/mojo-grimoire/issues/1576)).
