## A tuple literal given to Optional

```
def main():
    var o = Optional[Tuple[Int128, Int128]]((1, 2))
    print(o.value()[0])
```

A tuple literal that is an argument takes the types its elements have on
their own, here `Tuple[Int, Int]`, and a tuple does not convert to another
tuple type. The compiler rejects the program as `noMatchingInit`. The
specification converts each element to the type that `Optional` names, and
prints `1`. It rejects the same literal given to a function, a method or the
initializer of another type
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
