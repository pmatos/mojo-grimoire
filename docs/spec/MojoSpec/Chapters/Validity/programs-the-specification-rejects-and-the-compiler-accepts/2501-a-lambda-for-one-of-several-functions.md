## A lambda for one of several functions

```
def g[F: def(Int) raises -> None](f: F) raises:
    f(1)


def g[F: def(Int, Int) raises -> None](f: F) raises:
    f(1, 2)


def main() raises:
    g(lambda (x): print(x + 1))
    g(lambda (x, y): print(x + y))
```

The compiler tries a `lambda` that leaves out its types with each function of
the name, and runs the one that it and the other arguments fit. This prints `2` and
`3`. The specification gives the `lambda` the types of the first function that the
number of arguments fits, and then rejects the second call with
`invalidType`. For the same reason it accepts `g(lambda (x): print(x))` where two functions fit,
which is `ambiguousCall`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
