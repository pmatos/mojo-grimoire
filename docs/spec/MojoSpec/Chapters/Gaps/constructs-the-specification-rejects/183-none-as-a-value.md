## `None` as the type of a parameter or a field

```
def f(x: None):
    print(1)

def main():
    f(None)
```

The compiler accepts `None` as the type of a parameter and of a field, and
prints `1`. The specification rejects both as `invalidType`. It accepts
`None` as a value and as the type of a variable
([#183](https://github.com/pmatos/mojo-grimoire/issues/183)).
