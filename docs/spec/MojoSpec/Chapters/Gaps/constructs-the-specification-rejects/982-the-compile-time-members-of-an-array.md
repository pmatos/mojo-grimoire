## The types that are members of an array

```
def main():
    var a = [1, 2]
    var b: a.T = 3
    print(b)
```

The compiler prints `3`. The specification has the number of the elements,
`a.length`, but not the members that are types, such as `T`, `type` and
`device_type`
([#982](https://github.com/pmatos/mojo-grimoire/issues/982)).
