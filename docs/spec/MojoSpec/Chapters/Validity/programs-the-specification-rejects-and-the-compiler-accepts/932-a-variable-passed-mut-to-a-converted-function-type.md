## A variable passed mut to a converted function type

```
def inc(x: Int) -> Int:
    return x + 1

def unused(mut h: def(var Int) thin -> Int):
    pass

def main():
    var g: def(Int) thin -> Int = inc
    unused(g)
```

A variable of a function type passed `mut` or `ref` converts to the
parameter's type by the names of its parameters only, since the callee may
store into it a function of the parameter's type. The specification
rejects the call as `typeMismatch`. The compiler accepts it when the
callee never uses the parameter, and fails to instantiate the function
when the callee calls it. The conversion is classified
as `typeMismatch` ([#932](https://github.com/pmatos/mojo-grimoire/issues/932)).
