## A field of `self` in `__deinit__` moved out and refilled

```
@fieldwise_init
struct Keep(Movable):
    var a: Pt       # Pt has two Int fields, x and y
    var b: Pt

    def __deinit__(deinit self):
        var k = self.a^
        self.a.x = 1
        self.a.y = 2
        print(k.x, self.a.x)
```

The compiler rejects the destructor: `self.a` is never whole again. The
specification rejects the same shape outside a destructor, but accepts it
here ([#152](https://github.com/pmatos/mojo-grimoire/issues/152)).
