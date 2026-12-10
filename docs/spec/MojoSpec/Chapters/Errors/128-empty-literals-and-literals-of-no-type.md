# Empty literals and literals of no type

```
def main():
    var u = []
```

`var u = []` is
"cannot emit an empty list without a contextual type" in the compiler, and
`invalidType` in the specification
([#128](https://github.com/pmatos/mojo-grimoire/issues/128)); `print([1,
True])` is "could not infer type of parameter pack", and `typeMismatch` in
the specification ([#197](https://github.com/pmatos/mojo-grimoire/issues/197)).
