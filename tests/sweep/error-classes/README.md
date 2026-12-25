# Feature: the class of each error

A feature of the rule loop (#1596)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## The rule

Recorded on the cloud pin, 1.4.0.dev2026121305, for the probes of names
of the wrong kind (below); the rest of the feature is still a guess.

**The class says what is wrong with what the name denotes, measured
against what the place needs. It does not depend on which declaration
the name came from or on how the program reached it.** For a name where
a type is expected the compiler first finds what the name denotes, then
asks of it what the place asks:

1. A name that nothing in scope declares is `unknownVariable`. A field
   or a method of the struct named bare, without `self.`, counts as
   undeclared ("cannot access instance field 'a' directly", `fieldname_field`,
   `methodname_field`).
2. A name with several declarations, an overloaded function of the
   program's or the prelude's `len`, is `ambiguousCall` wherever a
   single declaration is needed ("cannot form a reference to overloaded
   declaration"). A String method named without a call is the same
   message (`../string-members/eq_bound`).
3. A value where a type is needed is `valueAsType`: a variable (a
   dynamic value), a function or a literal (a compile-time value).
4. A compile-time value whose type is not the type of the parameter it
   fills is `typeMismatch` ("'List' parameter 'T' has 'AnyType' type,
   but value has type …"). An overloaded function there is the same
   mismatch, in other words ("cannot convert function to non-function
   type 'AnyType'"). A variable there is still rule 3: a parameter must
   be a compile-time value before its type is asked.
5. A type of the wrong sort for its place: a struct, `Int` included,
   in a conformance list is `traitConformance`, and a trait as a field's
   type is `invalidType`.

6. A member of a name (`N.x`) asks first what `N` is. For a function
   declared once, a trait and a type, a member that it lacks is
   `unknownAttribute`, read, assigned or called (`m_*`, `k891_*`). For an
   overloaded function it is `ambiguousCall` (rule 2, `m_over_*`). A
   parameter of a generic type is `arityMismatch`, since nothing gives it
   (`m_type_param`, `m_gen_T_set`, `k1246_T`), and nothing in a trait can be
   used through the trait's own name (`m_trait_Writer_write`).
7. `Self` outside a struct is a name that nothing declares, in every place
   (`k1000_*`), and `None` as an element type is a value of the wrong type,
   whatever holds it (`k1554_*`). An expression in a parameter place is
   converted as a literal is (`k1535_*`), and only one with a variable in it
   is `valueAsType` (`k1535_var_sum`).
8. The origin of a reference must be one of the function's parameters: a name
   that nothing declares is `unknownVariable`, and anything else that is no
   parameter `escapingReference` (`k440_*`). An element whose type has a
   `__setitem__` and no `__getitem__` is `missingMethod` (`k310_*`), and an operand that fits
   no overload of an operator `typeMismatch` (`k186_*`).

The places come in two families, and only the family matters, never
the position within it:

- **Type places**: a variable's annotation (`ann`), a parameter's type
  (`param`), a result (`result`), a field's type (`field`), a parameter
  of a function type (`fntype`), and a struct's conformance list (`conf`),
  which also needs a type first.
- **Parameter places**: an argument of a generic struct's parameter list,
  `List[K]` (`list`), `Array[K, 1]` (`array`), `List[List[K]]` (`nested`)
  and `List[K]()` (`ctor`). The argument is converted to the parameter's
  declared type, `AnyType` for an element type, so a value is a mismatch
  (rule 4), not a value where a type was wanted (rule 3).

## Probes

### Names of the wrong kind where a type is expected

The `kind_K_P` probes put a name of each kind `K` in each place `P`.
The kinds are a local variable (`var`), a function of the program's
(`fn`), an overloaded one (`fnover`), the prelude's overloaded `len`
(`len`), an integer literal (`lit`), a struct of the program's
(`struct`), `Int` (`int`), a trait of the program's (`trait`) and the
prelude's `Copyable` (`copyable`). `ok` means the compiler accepts the
program; an empty cell is not probed (a variable cannot be in scope
there, or a literal is no name at all).

| | `ann` | `param` | `result` | `field` | `fntype` | `conf` | `list` | `array` | `nested` | `ctor` |
|---|---|---|---|---|---|---|---|---|---|---|
| `var` | valueAsType |  |  |  | valueAsType |  | valueAsType | valueAsType | valueAsType | valueAsType |
| `fn` | valueAsType | valueAsType | valueAsType | valueAsType | valueAsType | valueAsType | typeMismatch | typeMismatch | typeMismatch | typeMismatch |
| `fnover` | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | typeMismatch | typeMismatch | typeMismatch | typeMismatch |
| `len` | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | ambiguousCall | typeMismatch | typeMismatch | typeMismatch | typeMismatch |
| `lit` | valueAsType | valueAsType |  | valueAsType | valueAsType |  | typeMismatch | typeMismatch | typeMismatch | typeMismatch |
| `struct` | ok | ok | ok | ok | ok | traitConformance | ok | ok | ok | ok |
| `int` | ok | ok | ok | ok | ok | traitConformance | ok | ok | ok | ok |
| `trait` | ok | ok | (body) | invalidType | ok | ok | typeMismatch | typeMismatch | typeMismatch | typeMismatch |
| `copyable` | ok | ok | (body) | invalidType | ok | ok | typeMismatch | typeMismatch | typeMismatch | typeMismatch |

Every cell follows the rule. Each row keeps one class across a family,
and the class changes only between the two families. The 22 first
probes (`ann`, `list`, `param`, `result` and `conf` of the first five
kinds) were recorded by #1647; this change adds the other 64 and the
last four kinds.

The model now agrees with every cell of the table (see "The model"
below).

### Trait cases

Traits are their own feature (#1333), so `behind.json` lists the
`trait` and `copyable` probes that disagree under it, not under this
one. What they show, for that feature: the compiler accepts a trait as
a variable's, a parameter's or a function type's parameter type, and as
a result (`kind_trait_result` and `kind_copyable_result` are rejected
in the body, by `K(1)` with "invalid call to '__init__': no candidates
found", `noMatchingInit` since the traits feature classed it, and by `return 1` with "cannot implicitly
convert 'IntLiteral[1]' value to 'Copyable'"). A trait is no type of a
field ("struct fields do not support trait types") and no value of a
parameter whose type is `AnyType` (its value is an `AnyTrait[K]`).

### Prelude names in both families

The `pre_N_ann` and `pre_N_list` probes put each name `N` of the
prelude, its traits and the rest, as a variable's annotation (a type
place) and as `List`'s element type (a parameter place): 326 probes,
generated by a throwaway script, recorded in the cloud (the function
`slice`'s are `pre_slice_fn_*`, apart from the type `Slice`'s by more
than case). The five
`__mlir_` names are the compiler's own and are left out. Each name keeps
one pair of results, and the pairs are the kinds of the rule:

| Kind | Names | `ann` | `list` |
| --- | --- | --- | --- |
| trait | 30, all of `preludeTraits` | ok | typeMismatch |
| type | 41, `Int8`, `Float64`, `StopIteration`, … | ok | ok |
| generic type, not bound | 35, `SIMD`, `Optional`, `Span`, `reflect`, … | invalidType | typeMismatch |
| value, no function | 12, the origins, `SomeTypeList`, `std` | valueAsType | typeMismatch |
| function declared once | 21, `print`, `abs`, `swap`, … | valueAsType | typeMismatch |
| overloaded function | 23, `len`, `min`, `range`, … | ambiguousCall | typeMismatch |
| dynamic value | `__is_run_in_comptime_interpreter` | valueAsType | valueAsType |

A generic type alone is "'SIMD[_, _]' is not concrete, use '[]' to bind
missing parameters", which `diagnostics.json` now classes `invalidType`:
a type no value may have. The dynamic value behaves as a variable does
(rule 3), and `None` as an element type is a value of the wrong type
(rule 4), as #1554 asks.

### The model

The model reads what a name denotes (`MojoGrimoire.Check.nameKind`, with
the prelude's kinds as tables in `Check/PreludeNames.lean`) and gives
the error of its kind in its family (`nameError`), in every type place,
in a conformance list and as a type argument, reading an integer literal
in a type as a value (`literalTy`). A trait is a type no value converts
to, and its construction is `noMatchingInit`.

It agrees with every `kind_K_P` probe and with 318 of the 326 prelude
probes. The members of prelude names follow rule 6 (`Check/NamedValues.lean`,
`Check/PreludeAttributes.lean`). This folder's own `behind.json` lists 40
probes, two of them under other features (`k1216_self`, #1891, and
`k1220_alloc`, #1822). The rest are:

- the four prelude types that the model has no values of (`AddressSpace`,
  `OriginSet`, `RawFileDescriptor` and `SIMDLength`, 8 probes);
- a missing member of a generic type other than `List`, which is
  `unknownVariable`, since the model has no list of what those types have
  (`m_gen_*`, `m_type_param2`, `m_type_param4`), and a parameter of a type
  with its brackets (`m_param_of_applied`);
- origins that are no parameter, which are `invalidOrigin` (`k440_undeclared`,
  `k440_function`, `k440_struct`);
- `Self` as the name of a variable outside a struct, which it accepts
  (`k1000_var`, `k1000_ref`);
- operands of `+` that fit nothing (`k186_int_*`), such an element behind a getter
  (`k310_getter_setter_only`) and two constants in brackets (`k1535_const`,
  `k1535_unknown_sum`);
- nine of the folded programs below, and those of the review of the spec.

### The folded examples

The `iNNNN` programs are the examples of the folded issues, copied as
they were, and recorded by #1607. Six of their diagnostics had no class;
the patterns of `tests/conformance/diagnostics.json` now class them:

| Program | Compiler's first error | Class |
| --- | --- | --- |
| `i1389` | cannot convert function to non-function type 'AnyType' | `typeMismatch`, by rule 4 (was `invalidType`) |
| `i1436` | unnamed argument must be positional-only | `invalidType`, as "unnamed argument cannot follow named argument" |
| `i1553` | cannot use a dynamic value in call argument | `valueAsType`, as the other "dynamic value" messages |
| `i638_1` | structs only conform to traits or trait compositions; … | `traitConformance` |
| `i638_2` | expected a type, not a value | `valueAsType` |
| `i976` | destructor must not declare 'raises'; … | `invalidReturn`, as a special method's other wrong signatures |

The seventh, `i1557` ("expected argument name" for a parameter named
`class`), is a rejection while parsing, which no suite program holds
([conformance-parse-rejections.md](../../../docs/decisions/conformance-parse-rejections.md));
`tests/parse/reserved_7.cases.json` already has it as
`reserved_prose_113`, and the model agrees, so it is removed here.

The `kNNNN_*` programs (`folded_1`, `folded_2`) are the examples that the folded
issues give in words, with others of the same kind beside them.

The rest of the folded examples (`i857`, `i922`, `i933`, `i1123`,
`i1154`, `i1166`, `i1173`, `i1248`, `i1250`, `i1285`, `i1485`, `i1565`)
are not about names of the wrong kind.

## Found in the review of the spec

`appendix.cases.json` holds disagreements that a review of the
specification's Appendix A found on 2026-12-23. Lists and arrays of a struct
without equality, compared with `==`, are `violatedConstraint` in the
compiler; the model reports `implicitCopy`, or `typeMismatch` beside an empty
literal (`eq_*`). A conformance to `List` is `invalidType`, and one of a
struct to itself `recursiveStruct` (`conforms_*`). A generic function that
leaves its `out` result unset is `uninitializedAtExit`
(`out_generic_unset`).

## Folded issues

- #186, Report a struct or list operand that fits no operator as typeMismatch, not implicitCopy: `k186_*`
- #310, Class a setter-only subscript assigned through a getter as missingMethod: `k310_*`
- #440, Give an origin that names no parameter the compiler's class, not invalidOrigin: `k440_*`
- #638, Classify a conformance that names a declaration which is not a trait: `i638_1`, `i638_2`
- #857, Reject a struct that lacks the requirements of a prelude trait it declares: `i857`
- #891, Report a field that a prelude type or trait lacks as unknownAttribute: `k891_*`
- #922, Report an assignment to Self in a method as immutablePlace: `i922`
- #933, Report a field or method of a function's name as unknownAttribute: `i933`
- #976, Reject a destructor that declares raises, as the compiler does: `i976`
- #1000, Reject a declaration named Self, as the compiler does: `k1000_*`
- #1123, Reject a free function named __iadd__ that declares a result: `i1123`
- #1154, Report missing __mlir_bool__ for a non-Bool result of __bool__ in if and while: `i1154`
- #1166, Report print(Self) in a method as notPrintable, as for the struct name: `i1166`
- #1173, Classify the argument and receiver errors of __new__: `i1173`
- #1246, Report the other uses of the type List as the compiler does: List[Int].x, List = 1, print(List): `k1246_*`
- #1248, Report an assignment to a struct's method used on its name, P.m = 1, as immutablePlace: `i1248`
- #1250, Report a member that a struct lacks, used on Self, as unknownAttribute: `i1250`
- #1285, Report an assignment to a list method name as immutablePlace: `i1285`
- #1389, Classify function names used where a type is required: `i1389`
- #1436, Reject an unnamed function-type parameter before a named one without a positional-only separator: `i1436`
- #1485, Classify missing and mismatched parameters of StringLiteral: `i1485`
- #1553, Classify a dynamic call argument inside a collection element type: `i1553`
- #1554, Classify None supplied as the element type of List or Array: `k1554_*`
- #1557, Report a parameter's unbindable name at the comma before it: covered by `tests/parse` (`reserved_prose_113`)
- #1565, Report a list as the index of an assigned Int element as typeMismatch: `i1565`
