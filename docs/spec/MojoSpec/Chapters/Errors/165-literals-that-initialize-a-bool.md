# Literals that initialize a Bool

```
def main():
    var b = True
    print([2] == b)
```

The compiler converts `[2]` to the other operand's type, a `Bool`, and
reports `noMatchingInit`. The specification reports `typeMismatch`
([#165](https://github.com/pmatos/mojo-grimoire/issues/165)). A literal on
the left of a comparison with a `Bool` that starts with an integer
literal and holds an empty literal, `print([1, []] == b)`, is
`noMatchingInit` in the compiler and `invalidType` in the specification
([#165](https://github.com/pmatos/mojo-grimoire/issues/165)).
An inner literal compared with an array of `Bool`s, `a == [[True]]`, a
literal on the left of a list of `Bool`s, `[[True]] == bs`, and a `Bool`
compared with a literal, `b == [1]`, are `noMatchingInit` in the compiler
and `typeMismatch` or `implicitCopy` in the specification
([#165](https://github.com/pmatos/mojo-grimoire/issues/165)).
