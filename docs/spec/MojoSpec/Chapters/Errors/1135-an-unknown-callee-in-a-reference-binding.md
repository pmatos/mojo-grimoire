# An unknown callee in a reference binding

```
def main():
    ref r = nope(1)
    print(r)
```

The compiler rejects `nope` as an unknown declaration. The specification
rejects the binding because its value is not a reference. It rejects a field
of such a call, `nope(1).a`, in the same way
([#1135](https://github.com/pmatos/mojo-grimoire/issues/1135)).
