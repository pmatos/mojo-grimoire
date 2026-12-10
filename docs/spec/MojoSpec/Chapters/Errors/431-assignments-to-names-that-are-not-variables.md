# Assignments to names that are not variables

```
@fieldwise_init
struct P(Movable):
    var x: Int

def main():
    P = 5
```

The compiler reports an assignment, without `var`, to a struct of the
program or to a subscript of a library function as `immutablePlace`. The
specification reports `unknownVariable`
([#431](https://github.com/pmatos/mojo-grimoire/issues/431)).

For `String = 5`, the compiler reports `immutablePlace`, while the
specification reports `unknownVariable`
([#445](https://github.com/pmatos/mojo-grimoire/issues/445)).

For `Sized = 1`, and an assignment to most other traits of the prelude,
the compiler reports `immutablePlace`, while the specification reports
`unknownVariable`
([#875](https://github.com/pmatos/mojo-grimoire/issues/875)).
