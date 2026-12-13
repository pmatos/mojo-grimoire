# Moving a value into a part of itself

```
a.bs[0].a = a^
```

Here `a` has type `A`, its field `bs` is a list of `B`, and each `B`
has a field `a` of type `A`. Moving `a` into that field is
`argumentExclusivity` in the compiler and `uninitializedUse` in the
specification ([#158](https://github.com/pmatos/mojo-grimoire/issues/158)).
