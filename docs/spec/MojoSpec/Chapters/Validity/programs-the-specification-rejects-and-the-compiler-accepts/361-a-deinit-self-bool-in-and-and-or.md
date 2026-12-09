## A `deinit self` `__bool__` in `and` and `or`

```
@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int
    def __bool__(deinit self) -> Bool:
        return self.n != 0

def main():
    var a = T(0)
    var b = T(2)
    var res = a or b
    print(res.n)
```

The compiler consumes a copy of the operand to test it, and prints `2`.
The specification rejects the `deinit self` as `invalidConvention`
([#361](https://github.com/pmatos/mojo-grimoire/issues/361)).
