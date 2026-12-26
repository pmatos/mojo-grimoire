import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.Keywords
import MojoGrimoire.Core.ForeignLayout

/-!
The uses of arguments given by keyword, and of the markers of parameters,
that are outside the subset (#1740), and the calls of C functions that are.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- An argument given by keyword to a function of the standard library, whose
parameters the model does not name (#1740). -/
def outsideKeyword (x : Name) : String := s!"the keyword argument `{x}` of a standard library call"

/-- A subscript with several indices, or with one that only its name gives,
where the model reads its place and calls no method (#1740). -/
def indicesOutside (f : Name) : Option String :=
  if f == indicesCall then some "a subscript with several indices or a keyword, used as a place" else none

/-- The call of the C function `c`, of the type `t`, when it passes or takes
values that the model does not pass to C (#1907). A `String` is an error of
its own, and a type parameter stands for the types it has in the calls that
run. The result of the type `NoneType`, which is not that of `None`, is only
left unused (`resultUnused`). -/
def foreignOutside (prog : Program) (t : Ty) (c : Expr) : Option String :=
  match foreignCallee? c, t with
  | some f, .fn ps r _ =>
    let parameter (t : Ty) := prog.structs.any fun sd => sd.archetype && t == .struct sd.name
    -- The compile-time pass has not made the type of an optional value yet.
    let optional (t : Ty) := if let .fn _ r _ := t then appliedGeneric? r == some "Optional" else false
    let known (t : Ty) := optional t || t matches .string | .str _ | .unknown || parameter t || (foreignKinds prog t).isSome
    if r == .noneType then some "a value of the type `NoneType`"
    else if known r && ps.toList.all (known ·.2.2) then none
    else some s!"a type that a call of the C function `{f}` passes or takes"
  | _, _ => none

/-- The expression `e` of a statement that leaves its value unused, for what
is outside the subset in it: a C function called for nothing may as well give
an `Int`. -/
def resultUnused : Expr → Expr
  | .callValue (.fn ps .noneType x) c args => .callValue (.fn ps .int x) c args
  | e => e

end MojoGrimoire.Parse
