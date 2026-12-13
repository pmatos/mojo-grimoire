# A conversion of a function value that is not a name

```
def inc(x: Int) -> Int:
    return x + 1

def main():
    var g = inc
    var h: def(var x: Int) thin -> Int = g
    print(h(1))
```

A function's name converts to a type that turns a `read` parameter into
`mut` or `var`, or adds `raises`. The compiler rejects that conversion of
any other value of a function type, such as a variable, with "TODO:
function type conversions between closures not supported yet", classified as
`typeMismatch`. The specification converts such a value by the names of its
parameters only. Recording the diagnostic is tracked in
[#932](https://github.com/pmatos/mojo-grimoire/issues/932).
