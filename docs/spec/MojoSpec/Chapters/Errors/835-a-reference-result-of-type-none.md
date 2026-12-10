# A reference result of type None

```
def f(a: List[Int]) -> ref [a] None:
    pass

def main():
    print(1)
```

The compiler accepts the signature and reports the body: a missing
return, `missingReturn`, or "value of type 'None' doesn't have a memory
origin in return value" for `return None`. The specification rejects the
signature, `invalidOrigin`
([#835](https://github.com/pmatos/mojo-grimoire/issues/835)).
