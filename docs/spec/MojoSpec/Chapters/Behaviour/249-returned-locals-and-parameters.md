# Returned locals and parameters

```
def f(b: T) -> T:       # T is ImplicitlyCopyable
    var r = T(7)
    return r
```

The compiler copies a returned local, then destroys it, so it prints one
more `del T 7` than the specification, which moves the local out
([#249](https://github.com/pmatos/mojo-grimoire/issues/249)). The same
holds for a `var` parameter returned as `return a`
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).
