## Operator methods on Bool values

```
def main():
    var b = True
    print(b.__eq__(False))
```

The compiler prints `False`. The specification reports
`unknownAttribute`. On a number, such a call is outside the subset
([#1114](https://github.com/pmatos/mojo-grimoire/issues/1114)).
