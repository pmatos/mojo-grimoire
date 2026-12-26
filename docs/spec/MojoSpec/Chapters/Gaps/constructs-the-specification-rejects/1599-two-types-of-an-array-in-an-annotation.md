## Two types of an array in an annotation

```
def main():
    var a = [1, 2]
    var b: a.T = 3
    var c: a.device_type = [b, 4]
    print(c[0], a.length)
```

The compiler prints `3 2`. The specification gives an array its `length`
and `T`, the type of its elements, and still rejects its types `type` and
`device_type` after a colon, though not as values, as in `_ = a.type`
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
