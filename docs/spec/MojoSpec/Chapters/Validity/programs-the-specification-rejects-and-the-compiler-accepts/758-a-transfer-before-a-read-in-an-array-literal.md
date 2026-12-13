## A transfer before a read in an array literal

```
@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

def main():
    var x = S(1)
    var a = [x^, x]
    print(a[0].n, a[1].n)
```

The compiler reads the second element before moving `x` and prints
`1 1`. The specification moves `x` when it checks the first element
and rejects the second as `uninitializedUse`
([#758](https://github.com/pmatos/mojo-grimoire/issues/758)).
