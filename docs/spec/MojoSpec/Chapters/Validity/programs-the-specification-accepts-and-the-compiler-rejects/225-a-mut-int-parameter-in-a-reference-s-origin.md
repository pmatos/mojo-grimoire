## A `mut` `Int` parameter in a reference's origin

```
def get(mut s: Int) -> ref [s] Int:
    return s
```

The compiler rejects the origin, since a value used by value, such as an
`Int` or a `TrivialRegisterPassable` struct, passed `mut` or `var` has no
origin that a reference may keep: `escapingReference`. The specification
accepts it, though it rejects such a value passed `read` in an origin
([#225](https://github.com/pmatos/mojo-grimoire/issues/225)).
Passed `var`, as in `def get(var s: Int) -> ref [s] Int`, it is rejected
by both, but the specification reports `invalidOrigin`, and at a call
before `get` it reports the call's argument errors first.
