## Returning a local that cannot be copied implicitly

```
def f() -> T:       # T is Movable, not ImplicitlyCopyable
    var r = T(7)
    return r
```

The compiler copies a returned local, so a `T` that cannot be copied
implicitly is `implicitCopy`, and must be returned as `r^`. The
specification moves the local out, and accepts it
([#249](https://github.com/pmatos/mojo-grimoire/issues/249)).
