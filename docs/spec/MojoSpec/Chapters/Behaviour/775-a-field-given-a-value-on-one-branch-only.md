# A field given a value on one branch only

```
    def __init__(out self, k: Int):    # V has fields a and b of type C
        if k > 0:
            self.a = C(1)
            print("a", self.a.id)
        self.b = C(3)
        print("mid")
        self.a = C(4)
```

For `V(1)` the compiler destroys the first value of `self.a` right after
its last use: `a 1`, `drop 1`, `mid`. The specification destroys it when
the new value is stored: `a 1`, `mid`, `drop 1`. A field of a local
variable that one branch fills is the same shape
([#775](https://github.com/pmatos/mojo-grimoire/issues/775)).
