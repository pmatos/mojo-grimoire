# Current decisions: extensions of a struct

This page says how the model has `__extension P:` (#2503). The rule and its
probes are in [tests/sweep/extensions](../../tests/sweep/extensions/README.md)
and the five folders beside it that its README names. The syntax errors are on
[a page of their own](conformance-parse-extensions.md).

Modular calls the feature unfinished, and many results are bugs, by the human's
[rulings of 2026-12-30](https://github.com/pmatos/mojo-grimoire/issues/2503).
The model still follows the compiler in all of them: each departure lands on its
own, after its entry in the decision log. The drafts are
`docs/conformance/compiler-bugs/issue-2503-*.json`.

## An extension is no part of its struct

Which bodies see an extension, what a bare name means in it, which members
clash and what its traits need all depend on where a member was written. So
each fact is kept:

- **The files are joined on tokens**, as for several files (#1817). A program
  with an extension is always joined, one of a single file too
  (`MojoGrimoire.Driver.runFiles`), and one without the word `__extension` is
  not. `Program.mark` is empty in the second, which is what most functions of
  this feature look at first, so that other programs are not slower.
- **A method stands among those of its struct**, with the number of its
  extension in a decorator that no program can write
  (`MojoGrimoire.Core.extensionDecorator`). Lookup, overloads, calls and
  elaboration then need nothing new.
- **Each extension has a head**, a function with no use, at the turn of the
  first extension of its file. It carries the errors that the extension has before its members
  are read, so they come at the right place among the others, and the
  list of its traits, constants and seers (`MojoGrimoire.Core.Extension`).
- **Bare names are rewritten before the check** to `Self.x` or to the static
  method's full name (`MojoGrimoire.Parse.FoundExtension.block`).

## What a use sees

`MojoGrimoire.Parse.LinkState.sees` gives the extensions that a file sees at
one moment, and it grows while names are resolved, so the order in which the
joining resolves names is part of the rule. A use of a member `x` that some
extension declares becomes a use of a *view*, `MojoGrimoire.Parse.MemberView`:
the name and the extensions seen. When all uses see all there is, the view is
dropped. Otherwise the struct gets, under the name of the view, a
copy of just the members that it finds.

A use that the program does not write by name, such as a subscript, a conversion or
`with`, has no token to turn into a view. It asks when the body is read:
`MojoGrimoire.Core.Program.sightOf` gives what a function sees, and
`MojoGrimoire.Core.Program.hiding` renames the methods that it does not see
(`MojoGrimoire.Core.unseenName`), so that every rule that looks a special method up by
name passes over them. An expression at file scope is read with the sight of its
file (`MojoGrimoire.Comptime.seeing`). It may be computed above the turn of the members that it
uses, so the number of the extension of each member is there from the start
(`MojoGrimoire.Comptime.startingDecorators`). Two constants of one name are told apart by the
extension's number (`MojoGrimoire.Core.usedConstant`,
`MojoGrimoire.Core.libraryConstantName`), since each file reads the first that it
sees.

Views need the type of the receiver only to tell a struct with extensions from
any other type (`MojoGrimoire.Comptime.seenName`).

## Conformances

The struct's own list stays as it is written. Whether a bound accepts the struct
is asked of the body that is being read (`MojoGrimoire.Comptime.State.meetsHere`):
it must see the extension, and the extension's head must have been checked, by its turn
or by an earlier lookup of a member (`MojoGrimoire.Comptime.noteLookups`). So the
pass that reads the bodies keeps the order of the checks when an extension
gives a trait, and only then
(`MojoGrimoire.Comptime.checkedOrder`). In a generic body that runs for a type,
the conformance holds.

A trait of `MojoGrimoire.Core.operationTraits`, such as `Sized`, is written into
the struct's list before the expansion, since the functions of the library that
ask for it look there. What holds such a value, a list or a tuple of it, does not get
the trait, so whatever asks an element for a trait must ask
`MojoGrimoire.Core.Program.holdsGiven` too (`heldEquatable`, `heldPrintable`,
`heldHashable`).

An implicit copy and a key of a dictionary ask for their traits like a bound
(`refuseCopy`, `refuseKeys` in `MojoGrimoire.Comptime.Lookups`). A trait that only the
struct can meet, such as `Movable`, still holds in the bodies, and the error
comes after theirs (`MojoGrimoire.Comptime.withGivenValues`).

A call through a type parameter runs the method that meets the requirement
(`MojoGrimoire.Comptime.requirementsFor`), also in a program without extensions: a struct
may have several methods of the name, and the names and default values are the
trait's. A requirement with `Self` or `Self.E` in its types is not in the program that
runs, so the pass that checks every declaration notes which method meets it
(`MojoGrimoire.Comptime.noteMet`). A member type `X.E` that only an extension's trait promises stays opaque
while the program is checked (`MojoGrimoire.Comptime.givenMember?`).

A struct that is `Copyable` or `Writable` has `copy`, `write_to` and
`write_repr_to` from the language. An extension's method of such a name gets another one
(`MojoGrimoire.Core.madeMethods`), so that `print` and copies keep using the first.

## Types of the library

They are no structs of the program, so a member of `__extension List:` is a
function or a constant of the file under a name of its own
(`MojoGrimoire.Parse.libraryMember`), and a use of it on a value of the type is a
call of that function (`MojoGrimoire.Comptime.libraryMembers`). A type can be
extended once `MojoGrimoire.Core.libraryParams` lists it with its parameters.
Members that call each other are generic functions that call each other with
types still open, so a rule for library types must work on an open type too.

An initializer of an extension competes with those that the parser already turns into
other forms, so the parser keeps the arguments as they are written beside its own
reading (`MojoGrimoire.Core.extendedMake`), only for a type that has such an
initializer.

## Rejected

- *Merging an extension into its struct*, as the issue first proposed: it loses
  the four facts above, and each has probes that then fail.
- *A list of extensions in `Program`*, beside the structs: each pass that
  walks the methods of a struct would need a second walk. The decorators carry
  the same facts, and only the passes that need them look.
