## None as a value

```
def main():
    var u = None
```

The compiler accepts `None` written as an expression, and as the type of a
parameter or of a field. The specification accepts `None` only as the value
of a call that returns nothing
([#183](https://github.com/pmatos/mojo-grimoire/issues/183)).
