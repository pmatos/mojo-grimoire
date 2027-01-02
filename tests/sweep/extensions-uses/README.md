# Extensions beside settled features

The sixth part of the feature of [extensions](../extensions/README.md)
(#2503). It has no rule of its own: the programs combine extensions with
features that are settled, in ways that real programs do.

- `t_*`, `a5_*`: members of every kind, default values, keyword arguments,
  `p[i] += 1`, errors as types, `sort`, comprehensions, references, names given
  to the struct by `comptime`. `None` itself has no members, but a value of the
  type `NoneType` finds those of an extension (`t_none`, `nt_*`,
  `a5_none_method_direct`, `a5_none_param`). The result of a function without
  one is a `None` too.
- `lb_*`: members of a library type that use each other, static methods and
  constants, with the type's parameters written or inferred.
- `um_*`: a method called on the type, `Self.f(self)`, `P.f(p)` and
  `Box[Int].f(b)`, in structs without an extension.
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
- `xc_*`: `ComplexSIMD` as the target. A struct that the library declares in Mojo
  takes an extension as any other type of the library does.
- `xe_*`, `ye_*`: extensions beside file descriptors (#2509), and of the library's structs that are
  files, descriptors, pipes, loggers and others.
- `moved_*`: programs of the suite and the sweep with their plain methods and
  constants moved into one or two extensions, before the struct, after it or at
  the end of the file. Of 670 such programs 659 give the same outcome, output
  and class of error, and the rule explains the others: `self` is not required
  (3), an error of the struct or of a body comes at another place in the order
  or a repeated method is none (7), and a method named `print` hides the function
  in its own body (1). All eleven are kept.
- `random_uses_*`: 12 of 160 generated programs, structs with extensions and uses of all
  kinds in one or two files. They are those that the model had wrong at first.

## Status

All probes are recorded and explained; see
[extensions](../extensions/README.md#status). The model disagrees on twenty, which
wait for other features (#2501):

- Ten are extensions of a struct of the library that is not in the model's list of targets, such as
  `FileHandle`, `Logger`, `Layout` or `RawFileDescriptor`. The model does not find the struct or its
  new member (`xe_raw`, `xe_borrowed`, `xe_owned`, `xe_pipe`, `ye_*`).
- The eight `r9_*` import `downcast` of `std.builtin.rebind`.
- `xc_init` gives `ComplexSIMD` an initializer that sets the fields one by one, which is outside the subset.
- `t9_intliteral` passes a `comptime` number to a parameter whose trait an extension gives to
  `IntLiteral`.
