import MojoGrimoire.Core.Program

/-!
The entries of a struct's list of traits that opt out of one (#2051).

A struct is `Movable` and `Deinitable` unless its list says `not Movable` or
`not Deinitable`. Such an entry stands among the struct's `conformances` in
its written form, `not K` or `not K else "message"`, with the message that an
error about it gives. An entry that no list may hold stands there too, in a
written form of the same mistake, so that the list is checked in one place
(`MojoGrimoire.Check.checkConformances`).
-/

namespace MojoGrimoire.Core

/-- The trait that the entry `c` of a struct's list opts out of. -/
def optedOut (c : Name) : Option Name :=
  if c.startsWith "not " then (c.splitOn " ")[1]? else none

/-- The trait that the entry `c` names, opted out of or not. -/
def entryTrait (c : Name) : Name :=
  if c.startsWith "not " then ((c.splitOn " ").filter (· != "not")).headD c else
  if c.endsWith " else \"\"" then (c.splitOn " ").headD c else c

/-- Whether the entry `c` is one that no list may hold: `not` written twice,
a message that is no string literal, a condition after `not K`, or a message
for a trait that is not opted out of. -/
def malformedEntry (c : Name) : Bool :=
  match c.splitOn " " with
  | "not" :: "not" :: _ | "not" :: _ :: "where" :: _ => true
  | "not" :: _ :: "else" :: m :: _ => !m.startsWith "\""
  | [_, "else", _] => true
  | _ => false

/-- Whether the entry `c` opts out of a trait with a message. -/
def entryMessage (c : Name) : Bool :=
  (c.splitOn " ")[2]? == some "else"

/-- Whether the struct `sd` opts out of the trait `k`. -/
def StructDecl.optsOut (sd : StructDecl) (k : Name) : Bool :=
  sd.conformances.any (optedOut · == some k)

/-- The traits of the prelude that the prelude's trait `k` inherits. -/
def preludeParents : Name → List Name
  | "Copyable" | "RegisterPassable" => ["Movable"]
  | "ImplicitlyCopyable" => ["Copyable", "Movable"]
  | "TrivialRegisterPassable" =>
    ["RegisterPassable", "ImplicitlyCopyable", "Copyable", "Movable", "Deinitable"]
  | "Comparable" => ["Equatable"]
  | "KeyElement" => ["Copyable", "Movable", "Hashable", "Equatable"]
  | "Iterator" => ["Movable", "Deinitable"]
  | _ => []

end MojoGrimoire.Core
