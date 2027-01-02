import MojoGrimoire.Core.Syntax

/-!
The functions of the program that only check compile-time code: when each has its turn among the
declarations, and which part of a declaration needs it (`MojoGrimoire.Check.FirstError`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- When a function of the program that only checks compile-time code has its
turn. Such code is checked once, by a function of its own that each use calls
and needs, body and all.

One of the file comes where it stands (`file`).
One of the struct or trait `s` comes after `before` of its members (`member`),
and a constant of the body at `who` that nothing uses comes after all bodies
of its kind (`unused`). `repeated` holds a name declared twice in the file, and
`twice` one that the trait `s`, or one of the struct `s`, has twice, at
least once for a constant;
`promised` what the traits of the struct `s` promise, and `used` has no turn. -/
inductive Turn where
  | repeated
  | twice (s : Name)
  | file
  | member (s : Name) (before : Nat)
  | unused (who : Name)
  | promised (s : Name)
  | used
  deriving BEq

/-- A declaration whose types and defaults may need compile-time code: a
free function by index; a method of a struct by index; an initializer of
one, the last 0 and those before it from 1; or the fields of a struct. -/
inductive Site where
  | func (i : Nat)
  | method (s : Name) (j : Nat)
  | init (s : Name) (k : Nat)
  | fields (s : Name)
  deriving BEq

/-- The part of a declaration that the default value of its parameter `x` is.
The type of `x` is the part `x`, and the result the part with no name. -/
def defaultPart (x : Name) : Name := x ++ "="

/-- The part of a struct that the conditions of its traits are, among its
`Site.fields`. -/
def traitsPart : Name := "$traits"

/-- The part that the `where` of the method `m` is, there too. -/
def wherePart (m : Name) : Name := "$where " ++ m

/-- The functions that check compile-time code, each with its turn, those that each needs
after its own statements, and those that each part of a declaration needs. -/
structure Checks where
  turns : List (Name × Turn) := []
  held : List (Name × List Name) := []
  needed : List ((Site × Name) × List Name) := []

end MojoGrimoire.Check
