# Current decisions: calls, attributes and conversions by a struct's methods

This page continues [semantics-own-operators.md](semantics-own-operators.md)
with the methods that a call, a subscript, an attribute or a conversion runs.
The rule here is the one that the probes of
[own-methods](../../tests/sweep/own-methods/README.md) gave (#2047), and that
page has the evidence.

- **A call of a value** `f(…)` is `f.__call__(…)`, on a variable, a field, or
  the result of another call. When the struct has several `__call__`, one with
  parameters in brackets, or one with a default value, it is resolved as that
  method call (`bindCalled`). `f[k](…)` gives the parameters when the struct
  has no `__getitem__` (`calledValue?`), and is else the call of the element.
- **Attributes.** `a.x`, where the struct of `a` has no member `x`, is
  `a.__getattr__("x")`, and `a.x = v` is `a.__setattr__("x", v)`. The model
  reads such an attribute as a subscript whose index is the name
  (`attributeIndex`), so all that holds for `a[i]` holds for it: with a setter
  it is a place that is read late, `a.x += v` reads and writes it, and without
  one it is a value. The two methods of each pair are found from each other
  (`getterFor`, `setterFor`).
- **Overloads.** `__getitem__`, `__setitem__`, `__getattr__` and `__setattr__`
  may have overloads or a type parameter (`TyEnv.getterCall`,
  `TyEnv.setterCall`). In a program with compile-time code the pass finds the
  declaration when one has parameters in brackets, and calls its instance
  (`openPart?`, `partCall`); `a[i] op= v` is then outside the subset. It is
  left for later with several setters too.
- **A reference to what a getter gives.** `ref r = a[i]` holds the value in a
  temporary, when the getter returns no reference, and a number has no place to
  refer to: `escapingReference`.
- **Conversions.** `Int(a)` needs `Intable` or `IntableRaising`, `Float64(a)`
  `Floatable` or `FloatableRaising`, `len(a)` `Sized` or `SizedRaising`, and
  `Bool(a)` `Boolable`: without the trait no initializer fits,
  `noMatchingInit`.
- **Conditions** need the method `__bool__` alone. One that gives no `Bool` is
  `missingMethod`.

Left for later: a slice beside other indices, `a[] = v` by a setter,
`__getitem_param__` and `__getattr_param__`, static special methods called on a
value, `*args` in a setter, and `Indexer`.
