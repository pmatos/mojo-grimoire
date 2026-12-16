# The last copy of a register-passable value

```
struct C(ImplicitlyCopyable, RegisterPassable): ...   # __deinit__ prints

def main():
    var q = C(1)
    var z = q
    print(z.n)
```

The compiler moves `q` into `z`, since nothing uses `q` later, and runs
the destructor once. The specification copies `q` and destroys the
original too. A `var` parameter and a field of a `@fieldwise_init`
construction are the same
([#1549](https://github.com/pmatos/mojo-grimoire/issues/1549)).
