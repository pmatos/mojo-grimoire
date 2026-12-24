# Current decisions: values that must be destroyed by a call

This page continues [the decisions on conformance
lists](semantics-struct-traits.md) with types that Mojo never destroys by
itself (#2051). The rules and their probes are in
[tests/sweep/explicit-destruction](../../tests/sweep/explicit-destruction/README.md)
and the three folders beside it that its README names.

## A struct's opt-outs are entries of its list

`not Movable`, `not Deinitable` and their messages stay in
`StructDecl.conformances` as they are written, and the functions of
`MojoGrimoire.Core.OptOut` read them. An entry that no list may hold stays
there too, so one function, `MojoGrimoire.Check.checkConformances`, checks
the whole list and gives the errors in the compiler's order. A trait with a
condition, `K where c`, is no such entry: it stands beside the list (#1945), and
the names of both are checked alike (`MojoGrimoire.Check.checkTraitNames`).
`@explicit_destroy` stays a decorator: it only adds a message to the entry
`not Deinitable`, and is an error without one.

Whether a type has a trait is one question, `MojoGrimoire.Check.lacksBound`,
for a struct that opts out, a type parameter whose bound does not give the
trait, and a type that holds one of these. So a generic body and a body over
a `not Deinitable` struct are checked by the same code.

## Elaboration says where Mojo would destroy a value

A program is rejected exactly where Mojo would have destroyed such a value.
The model already knows where that is: elaboration puts a drop there. So
there is no second analysis of where values end. The checker elaborates the
program, turns each way out of a call that may raise into a branch of its own
(`MojoGrimoire.Check.edgedProgram`), and runs the flow phase over the result
once more. A drop of a present value whose type lacks `Deinitable` is the
error `missingExplicitDestruction`.

Three things need code of their own:

- **Values that no variable holds.** Elaboration places no drop for a
  temporary, which the interpreter destroys at the end of its expression.
  `MojoGrimoire.Check.abandonedBlock` walks the body for them.
- **Which calls raise.** Elaboration may count a call that cannot raise as
  one that can, since an extra way out changes nothing for a value that Mojo
  destroys. Here it would reject a program, so `MojoGrimoire.Check.MayRaise`
  finds the method that each call names.
- **`deinit` parameters.** Such a parameter dies in parts, so the function may
  leave its fields to Mojo when each of them is `Deinitable`. One that is
  moved whole on some path only is an error on the others.

The check runs only on programs that have such a type
(`MojoGrimoire.Check.anyExplicit`), so it costs other programs nothing.

## The body of a default method

What dies in the body of a default method is looked at once, where its trait
stands, for a `Self` that has only what the trait gives. A struct that takes the
default records its name as `required`, and its copy of the body is not looked at
again (`MojoGrimoire.Check.uncheckedEnds`): a struct that opts out of
`Deinitable` can take a default that lets a `deinit self` end part by part.

## Destructors and methods by their names

`S.m` with no call is a function that takes the receiver first, as
`xs^.deinit_with(S.m)` needs it. The model makes that function on demand
(`MojoGrimoire.Parse.methodValue`), under a name that no program can write.
`__deinit__` can be called as a method too. A struct gets one only when some
body names it, so the programs that do not name it keep their declarations.

## What is left out

`forget_deinit` is a gap, listed in Appendix A of the specification.
