# Variables destroyed when an error leaves a function

```
@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

def bad(a: W) raises -> Int:
    raise Error("no")

def f() raises:
    var x = W(1)
    var y = W(2)
    var z = W(3)
    print(bad(y))
    print(x.n, z.n, y.n)

def main():
    try:
        f()
    except:
        print("caught")
```

When the error of a call leaves `f`, the compiler destroys the last declared
variable first, so it prints `del 3`, `del 2`, `del 1`. The specification
destroys them in the opposite order
([#1571](https://github.com/pmatos/mojo-grimoire/issues/1571)).
