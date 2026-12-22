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

## Control-flow completion

The shared rule that makes a branch or loop's condition and outgoing
destruction explicit, given its recursive block traversal. `elabIfWith`
schedules both branches and the protected body's second visit with the
handler continuation. `elabLoopWith` removes test temporaries from the loop
head, sets its own exit destinations, keeps returned Boolean-reference
origins until the test is read, and places ordered edge drops. Live and
summary-tree elaboration supply their distinct traversals and loop-entry
liveness; both use these operations in `MojoGrimoire.Elab.Elaborate`.

## Excused disagreement

A program of the suite or the probe sweep on which the model may disagree with
the compiler, because a list names it: `known.json`, for a ruled compiler bug,
or a `behind.json`, for a rule that the model lacks. `Excuses` in
`scripts/conformance_lists.py` holds the lists and judges each program from its
name and its differences. A listed program that agrees fails the check, so that
the change that fixes it takes it off its list.
