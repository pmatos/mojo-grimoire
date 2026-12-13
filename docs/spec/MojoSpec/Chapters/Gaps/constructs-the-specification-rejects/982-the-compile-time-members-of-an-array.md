## The compile-time members of an array

```
def main():
    var a = [1, 2]
    print(a.length)
```

The compiler prints `2`. The specification still rejects `length`, `type`
and `device_type` as unknown attributes of an array
([#982](https://github.com/pmatos/mojo-grimoire/issues/982)).
