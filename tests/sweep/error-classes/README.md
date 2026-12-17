# Feature: the class of each error

A feature of the rule loop (#1596)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.

## Hypothesis

A first guess, to be tested by the probes, not yet confirmed:

Each compiler diagnostic maps to one class of the model; the class depends on what is wrong, not on how the program reached it.

## Probes

The `iNNNN` programs are the examples of the folded issues, copied as
they were, and recorded by #1607. Six of their diagnostics had no class;
the patterns of `tests/conformance/diagnostics.json` now class them, by
the class of the nearest message already classed:

| Program | Compiler's first error | Class |
| --- | --- | --- |
| `i1389` | cannot convert function to non-function type 'AnyType' | `invalidType` |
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

### Names of the wrong kind where a type is expected

`i1389`, `i638_1` and `i638_2` are one question: what the compiler
reports when a name that is not a type stands where a type is expected.
The model reports `unknownVariable` for all of them. The `kind_K_P`
probes put a name of each kind `K` (`fn`, an overloaded `fnover`,
`struct`, `trait`, a local `var`) in each position `P`: a variable's
annotation (`ann`), a `List` parameter (`list`), a parameter's
annotation (`param`), a result (`result`) and a conformance list
(`conf`). Unrecorded. The folded examples suggest the rule depends on the
position, not only on the kind: a function is `invalidType` as a `List`
parameter but `valueAsType` in a conformance list. The recording decides.

## Folded issues

- #186, Report a struct or list operand that fits no operator as typeMismatch, not implicitCopy: no whole program; its examples are still to be written as probes
- #310, Class a setter-only subscript assigned through a getter as missingMethod: no whole program; its examples are still to be written as probes
- #440, Give an origin that names no parameter the compiler's class, not invalidOrigin: no whole program; its examples are still to be written as probes
- #638, Classify a conformance that names a declaration which is not a trait: `i638_1`, `i638_2`
- #857, Reject a struct that lacks the requirements of a prelude trait it declares: `i857`
- #891, Report a field that a prelude type or trait lacks as unknownAttribute: no whole program; its examples are still to be written as probes
- #922, Report an assignment to Self in a method as immutablePlace: `i922`
- #933, Report a field or method of a function's name as unknownAttribute: `i933`
- #976, Reject a destructor that declares raises, as the compiler does: `i976`
- #1000, Reject a declaration named Self, as the compiler does: no whole program; its examples are still to be written as probes
- #1123, Reject a free function named __iadd__ that declares a result: `i1123`
- #1154, Report missing __mlir_bool__ for a non-Bool result of __bool__ in if and while: `i1154`
- #1166, Report print(Self) in a method as notPrintable, as for the struct name: `i1166`
- #1173, Classify the argument and receiver errors of __new__: `i1173`
- #1246, Report the other uses of the type List as the compiler does: List[Int].x, List = 1, print(List): no whole program; its examples are still to be written as probes
- #1248, Report an assignment to a struct's method used on its name, P.m = 1, as immutablePlace: `i1248`
- #1250, Report a member that a struct lacks, used on Self, as unknownAttribute: `i1250`
- #1285, Report an assignment to a list method name as immutablePlace: `i1285`
- #1389, Classify function names used where a type is required: `i1389`
- #1436, Reject an unnamed function-type parameter before a named one without a positional-only separator: `i1436`
- #1485, Classify missing and mismatched parameters of StringLiteral: `i1485`
- #1553, Classify a dynamic call argument inside a collection element type: `i1553`
- #1554, Classify None supplied as the element type of List or Array: no whole program; its examples are still to be written as probes
- #1557, Report a parameter's unbindable name at the comma before it: covered by `tests/parse` (`reserved_prose_113`)
- #1565, Report a list as the index of an assigned Int element as typeMismatch: `i1565`
