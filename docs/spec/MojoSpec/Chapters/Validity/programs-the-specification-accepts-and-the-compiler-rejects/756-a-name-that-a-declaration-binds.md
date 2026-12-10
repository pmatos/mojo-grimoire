## A name `_` that a declaration binds

```
def main():
    var _: Int = 5
    print(_)
```

The compiler reads `var _: T = e`, `var _: T` and `ref _ = e` as discard
patterns that bind nothing, so a later read of `_` is `unknownVariable`,
and it rejects this program. It also rejects `_` as the name of a
function, a struct or a field. The specification binds `_` in each, and
prints `5` here. It also rejects two such declarations in one scope as
`duplicate`, where the compiler accepts them, and a bare `var _` as
`invalidType`, where the compiler gives `unknownVariable`
([#756](https://github.com/pmatos/mojo-grimoire/issues/756),
[#770](https://github.com/pmatos/mojo-grimoire/issues/770)).
