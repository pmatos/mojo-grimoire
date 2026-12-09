# Old values replaced by an assignment

```
def main():
    var h = Holder(Res(1, True), 5)
    print("go", h.r.go)
    print("mid")
    h.r = Res(10, False)
    print("after", h.r.id)
```

The compiler destroys a field's old value right after its last use:
`go True`, `drop 1`, `mid`. The specification destroys it at the
assignment: `go True`, `mid`, `drop 1`
([#396](https://github.com/pmatos/mojo-grimoire/issues/396)). Other
orders of an assignment's old value differ too: one read through an alias,
as in `ref r = a; a = first(r, b)`, one copied into a `var` parameter, and
a field of `self` in `__init__` beside a temporary
([#453](https://github.com/pmatos/mojo-grimoire/issues/453)).
