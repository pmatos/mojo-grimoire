# A var parameter returned by reference

```
def f(var a: S) -> ref [a] S:   # S is Movable, and prints as it is destroyed
    print("in")
    return a
```

The compiler destroys `a` at its last use before the `return`, here on
entry, so `f(s^)` prints the destructor's line and then `in`. The
specification destroys it at the `return`, after `in`
([#1186](https://github.com/pmatos/mojo-grimoire/issues/1186)). With
`return a^`, both destroy it after `in`.
