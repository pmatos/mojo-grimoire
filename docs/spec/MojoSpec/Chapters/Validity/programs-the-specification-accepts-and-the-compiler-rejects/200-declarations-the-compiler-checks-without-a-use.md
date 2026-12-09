## Declarations the compiler checks without a use

```
@fieldwise_init
struct T(Copyable):
    var n: Int
    def __iadd__(mut self, k: Int) -> Int:
        return 1
```

The compiler rejects an in-place operator method whose result is not
`None`, the operator methods of the wrong number of operands beyond those
the specification checks, and a second `__init__` or `__deinit__` of one
signature. The specification accepts each
([#200](https://github.com/pmatos/mojo-grimoire/issues/200),
[#215](https://github.com/pmatos/mojo-grimoire/issues/215),
[#419](https://github.com/pmatos/mojo-grimoire/issues/419)).
