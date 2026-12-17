# A field that the handler of a `try` assigns

```
@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)

@fieldwise_init
struct H(Movable):
    var u: W
    var v: W

def main():
    var k = 8
    var h = H(W(0, 20), W(0, 21))
    try:
        print(h.u.n)
        print("mid")
        if k == 7:
            raise Error("x")
        print("after")
    except:
        h.u = W(0, 70)
    print("end")
```

The compiler destroys `h` where the paths to the handler and to the rest of
the body part, and prints `0`, `mid`, `del 20`, `del 21`, `after`, `end`. The
specification destroys `h.u` after its last use, and gets stuck when it
destroys `h` after the body
([#1575](https://github.com/pmatos/mojo-grimoire/issues/1575)).
