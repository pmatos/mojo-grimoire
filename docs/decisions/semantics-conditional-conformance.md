# Current decisions: methods and conformances with a condition

This page continues [semantics-compile-time.md](semantics-compile-time.md) with
`struct B[X](K where c)` and methods with a `where` (#1945). The rule and its
probes are in
[tests/sweep/conditional-conformance](../../tests/sweep/conditional-conformance/README.md).

## Each copy has what its conditions give it

`MojoGrimoire.Comptime.expand` already gives each `B[...]` a struct of its own.
So a condition needs no place in the program that runs: the copy lists the
traits whose condition is true for its parameters, and has the methods whose
`where` is not false (`MojoGrimoire.Comptime.conditioned`). The other chapters
of the model see ordinary structs.

A struct can be moved and destroyed unless it says otherwise, so a copy whose
condition for `Movable` or `Deinitable` is false carries a mark that it is not,
`not Movable` among its conformances. A name cannot hold a space, so no program
can write the mark.

Rejected: conditions kept in the program that runs, which every later pass
would have to read.

## A condition that is not known

In the pass that checks each declaration once, `c` may be unknown. Then the
struct starts without the trait, and the claim that would give it is recorded.
Where such a claim comes to hold, in a body whose `where` proves it or in the
branch of a `comptime if`, the struct gets the trait
(`MojoGrimoire.Comptime.grantHeld`). `conforms_to(B[Z], K)` and `c` are one
claim, so each proves the other.

A struct that got a trait in one body keeps it in the whole pass, as a type
parameter does. So each use that needs the trait looks at its claim again
(`MojoGrimoire.Comptime.checkBounds`). One use does not: a value whose type can
be destroyed only in the other branch of a `comptime if` is not reported
(`gn_drop_gen_ctif`).

## What a struct owes its traits

`MojoGrimoire.Comptime.declaredConformances` checks each struct with a condition
once, with the condition of each trait known, and
`MojoGrimoire.Check.checkTraitRequirements` leaves these structs out. Its errors
come after those of the types of all bodies, as the compiler's do.

A method that is missing because of its condition is reported as the condition,
not as a missing method: the pass records why each is gone, and
`MojoGrimoire.Comptime.lackingWhere` looks the error up. The later passes need
no error of their own for it.

## Constructors and defaults that a condition gives

`B(copy=b)`, `B(move=b^)` and the `B()` of `Defaultable` are constructors that no
declaration shows. To infer the parameters from `b`, the pass adds their
signatures to those of the struct
(`MojoGrimoire.Comptime.givenInits`), whatever the condition says. The copy made
for the parameters has the constructor or not, and `lackingWhere` turns the error
into that of the condition.

A claim about a type parameter makes its archetype anew with one more bound
(`MojoGrimoire.Comptime.widen`), so it has all that a written bound would give.

A default method is left out only for a method of the struct with the same name and
parameters (`MojoGrimoire.Comptime.givenDefaults`), as without a condition.

## A claim that comes after the variable

A claim widens the archetype for the statements after it, so a variable that was
there would die as one of the new type does. The compiler does not let it. A pass
over the body as written finds the variables that a way keeps
(`MojoGrimoire.Comptime.refuseClaimed`) and records the error at the place of the
declaration.

Rejected: two archetypes for one parameter in a body. Each value would need the
one that held when it was made.

## What waits

- Which error is first between a missing requirement and an error in a
  body (`tr_default_own_where2`).
