# Extensions beside settled features

The sixth part of the feature of [extensions](../extensions/README.md)
(#2503). It has no rule of its own: the programs combine extensions with
features that are settled, in ways that real programs do.

- `t_*`, `a5_*`: members of every kind, default values, keyword arguments,
  `p[i] += 1`, errors as types, `sort`, comprehensions, references, names given
  to the struct by `comptime`. `None` itself has no members, but a value of the
  type `NoneType` finds those of an extension (`t_none`,
  `a5_none_method_direct`, `a5_none_param`).
- `d2_*`: values that die in, or are moved by, a method of an extension, and
  initializers.
- `e2_*`: enums and unions. A case has no bare name in the extension
  (`e2_bare_case`), and a constant is no pattern (`e2_pattern_const`).
- `g2_*`, `g3_*`, `g4_*`, `z_*`: generic structs. `g3_*` and `g4_*` pin what a
  parameter of a method does when it has the name of one of the struct's,
  point 5 of the rule.
- `r9_show_*`: the way serializers use extensions. A generic function asks
  `conforms_to(T, Sh)`, calls the method through `downcast`, and otherwise walks
  the fields with `reflect`. Extensions give `Sh` to `SIMD`, `Bool`, `String`,
  `List`, `Optional`, `Tuple` and `Dict`.
- `t9_*`: more structs of the library as targets, such as `Deque`, `Variant`,
  `ArcPointer`, `Codepoint` and `Path`.
- `moved_*`: programs of the suite and the sweep with their plain methods and
  constants moved into one or two extensions, before the struct, after it or at
  the end of the file. Of 670 such programs 659 give the same outcome, output
  and class of error, and the rule explains the others: `self` is not required
  (3), an error of the struct or of a body comes at another place in the order
  or a repeated method is none (7), and a method named `print` hides the function
  in its own body (1). All eleven are kept.

## Status

All probes are recorded and explained; see
[extensions](../extensions/README.md#status).
