# An unknown callee in a reference binding

```
def main():
    ref r = nope(1)
    print(r)
```

The compiler rejects `nope` as an unknown declaration. The specification
rejects the binding because its value is not a reference
([#1135](https://github.com/pmatos/mojo-grimoire/issues/1135)).
