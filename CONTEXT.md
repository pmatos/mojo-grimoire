# Domain glossary

## Literal formation

The shared rule that gives a literal its expression form and inferred result
type from its annotation, the surrounding expected type, and its converted
elements. Fresh expression inference and comparison retyping use the same
rule, `literalResult` in `MojoGrimoire.Parse.Compared`, while converting the
elements differently.

An **open literal** has the annotation `unknown`. A list or array expectation
gives it that annotation; otherwise its first element determines its inferred
array type while its annotation stays `unknown`. An `Int` expectation has
special rules: a singleton of type `Int` becomes its element, except when the
element is made only of literals and operators, and other lengths stay
annotated `Int` for validation to reject. An explicit annotation takes
precedence over the surrounding expectation.

## Call completion

The ordered validation after a call's arguments have been checked: recheck
their captured locations, load pending getters, release literal-argument
cleanup, mark consumed arguments moved, determine and record changed places,
recheck `Int`-element temporaries, record instantiation, and validate the
result. Ordinary calls and calls using saved argument origins share
`finishCallWith` in `MojoGrimoire.Check.Ownership`. Each supplies its own
delayed computation of changed places, run in the state left by cleanup
and transfers.
