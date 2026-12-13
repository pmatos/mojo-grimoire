## The self of a deinit self method as an origin

```
@fieldwise_init
struct T:
    var x: Int

    def me(deinit self) -> ref [self] Self:
        return self
```

The compiler accepts the method. The specification rejects it as
`invalidOrigin`, also when it returns `self^`
([#1204](https://github.com/pmatos/mojo-grimoire/issues/1204)).
