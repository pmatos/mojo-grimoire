## `not` of an `Int`, and of a struct whose `__bool__` gives no `Bool`

```
def main():
    print(not 1)
```

The compiler prints `False`. For a struct whose `__bool__` returns an
`Int`, `not s` applies `__invert__` to that `Int`, so it prints `-3` when
`__bool__` returns `2`. The specification rejects both as `typeMismatch`
([#179](https://github.com/pmatos/mojo-grimoire/issues/179),
[#420](https://github.com/pmatos/mojo-grimoire/issues/420)).
