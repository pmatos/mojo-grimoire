## A name `_` that a declaration binds

```
def _() -> Int:
    return 7

def main():
    print(_())
```

The compiler rejects `_` as the name of a function, a struct or a field
while it parses the program. The specification binds `_` in each, and
prints `7` here
([#770](https://github.com/pmatos/mojo-grimoire/issues/770)).
