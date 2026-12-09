## The initializer of a struct with no fields

```
struct E(Movable):
    def __init__(out self):
        pass
```

The compiler accepts it. The specification rejects it as
`uninitializedAtExit`, since nothing initializes `self`
([#161](https://github.com/pmatos/mojo-grimoire/issues/161)).
