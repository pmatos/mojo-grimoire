## The members of the type of an array

```
def main():
    print(Array[Int, 3].length)
```

The compiler prints `3`. The specification has the number and the type of the
elements as members of an array, `a.length` and `a.T`, but not of its type, and
not the types `type` and `device_type` at all
([#982](https://github.com/pmatos/mojo-grimoire/issues/982)).
