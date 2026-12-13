# A bracket left open in a body

```
def g():
    print(1

def h():
    pass

def main():
    print(1)
```

The compiler reports line 2, where the statement with the open bracket
stands. The specification continues the line until the bracket closes, and
reports a later line
([#1207](https://github.com/pmatos/mojo-grimoire/issues/1207)).
