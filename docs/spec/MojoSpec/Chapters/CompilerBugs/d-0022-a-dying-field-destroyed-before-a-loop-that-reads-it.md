# A dying field destroyed before a loop that reads it (D-0022, provisional)

```
    def __deinit__(deinit self):    # W's fields a: C, then b: C;
                                    # C prints `drop` and its id when destroyed
        var i = 0
        while i < 2:
            print("loop", self.a.id, i)
            i += 1
        print("after", self.b.id)
```

The compiler destroys `self.a` before the loop, and the loop then reads
its `id`: `drop 1`, `loop 1 0`, `loop 1 1`, `after 2`, `drop 2`. It does
so in the body and in the test of a `while` loop, in `__deinit__` and in
another method that takes `deinit self`; when the field holds a `List`
that the loop reads, it rejects the program instead. A field of a local that
the loop reads and a later assignment replaces also dies before the loop.
The specification destroys `self.a` after the loop, at its last use, as the compiler does
without the loop or with a read of the field after it: `loop 1 0`,
`loop 1 1`, `drop 1`, `after 2`, `drop 2`
([#898](https://github.com/pmatos/mojo-grimoire/issues/898)).
