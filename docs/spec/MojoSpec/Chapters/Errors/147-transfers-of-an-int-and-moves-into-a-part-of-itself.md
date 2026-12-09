# Transfers of an Int, and moves into a part of itself

```
def f(x: Int):
    var u = x^.nope
```

The compiler takes `x^` of an `Int` as the place `x`, and reports that
`Int` has no attribute `nope`, `unknownAttribute`; the specification
reports `transferFromBorrowed`
([#147](https://github.com/pmatos/mojo-grimoire/issues/147)). A value
moved into a place inside itself, `a.bs[0].a = a^`, is
`argumentExclusivity` in the compiler and `uninitializedUse` in the
specification ([#158](https://github.com/pmatos/mojo-grimoire/issues/158)).
