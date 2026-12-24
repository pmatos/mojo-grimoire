import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Core.Types

/-!
The binding of the arguments of a call of the standard library that gives
one by keyword (#1740): the call passes them by position, in the order of
the parameters (`MojoGrimoire.Check.libraryFunction`), or names the reason
why they do not bind.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The arguments that fill the first parameters, by the place of each in
the text (`bindArgs`); none when a parameter that is left out stands before
one that is given, as the model passes no value for it. -/
def leading (filled : List (Option Nat)) : Option (List Nat) :=
  let given := filled.takeWhile (·.isSome)
  if (filled.drop given.length).any (·.isSome) then none else some (given.filterMap id)

/-- The arguments that fill the parameters `ps`, by the place of each in the
text (`bindArgs`), and the names of the parameters that the last of them fill
where the function has some that only a keyword reaches. Any other function has
values only for its first parameters (`leading`). -/
def fillers (ps : List Formal) (filled : List (Option Nat)) : Option (List Nat × List Name) :=
  if !ps.any (·.kind == .keyword) then (leading filled).map (·, []) else
  let given := filled.zip ps
  let front := given.takeWhile fun (i, p) => i.isSome && p.kind != .keyword
  let rest := (given.drop front.length).filterMap fun (i, p) => i.map (·, p.name)
  some (front.filterMap (·.1) ++ rest.map (·.1), rest.map (·.2))

/-- The callee and the arguments of a call of `f`, whose overloads have the
parameters `cs`, with the values `values` given by the names `names`. `turned`
says whether the order of the text differs from that of the parameters in
what the call does, which the model does not follow here. It gives none for
that call and for one whose parameters the model does not name. -/
def bindLibrary (cs : List (List Formal)) (f : Name) (names : List (Option Name))
    (values : List Expr) (turned : List Nat → Bool) : Option (Name × List Expr) :=
  let found := cs.filterMap fun ps => (bindArgs ps names).toOption.map (ps, ·)
  if names.any (·.any unmodelledParameters.contains) then none else
  match cs, found with
  | [], _ => none
  | _, (ps, filled) :: _ => do
    let (order, given) ← fillers ps filled
    guard (!turned order)
    some (givenCallee given f, order.filterMap (values[·]?))
  | [ps], [] => match bindArgs ps names with
    | .error why => some (misboundCallee why, values)
    | .ok _ => none
  -- No form of `range` takes four arguments.
  | _, [] => some (if f == "range" then (f, values ++ List.replicate 4 (.bool false))
      else (noMatchName f, values))

/-- The callee and the arguments of a call of `print` or `String`, `f`, whose
arguments `values` are given by the names `names`: the arguments in the order
of the text, after the layout that says which are `sep` and `end`. A
literal `flush` changes nothing that a program sees, and any other is
outside the subset, which none stands for. `String(unsafe_from_utf8=b)` is a
conversion of the bytes `b` (#1820), and `String(unsafe_from_utf8_ptr=p)` one of
the bytes at the pointer `p` up to a zero one (#2086). -/
def bindText (f : Name) (names : List (Option Name)) (values : List Expr) :
    Option (Name × List Expr) := do
  guard (f == "print" || f == "String")
  if let ("String", [some "unsafe_from_utf8_ptr"], [e]) := (f, names, values) then
    return (foreignString, [.method (heldForeign e) bytesAtMethod []])
  if let ("String", [some x], [e]) := (f, names, values) then
    if decodeKeywords.contains x || x == "from_utf8_lossy" then
      guard (x != "from_utf8_lossy" && !(e matches .list ..))
      return (stringCallee (textFunctionName x), values)
  let known := if f == "print" then ["sep", "end", "flush"] else ["sep", "end"]
  if let some x := names.findSome? fun n => n.filter (!known.contains ·) then
    return (if f == "print" then misboundCallee (.unexpected x) else noMatchName f, values)
  let given := (names.zip values).filter fun (n, e) => !(n == some "flush" && e matches .bool _)
  guard (given.all (·.1 != some "flush"))
  let place (x : Name) := given.findIdx? (·.1 == some x)
  pure (f, TextLayout.mark ⟨place "sep", place "end"⟩ :: given.map (·.2))

end MojoGrimoire.Parse
