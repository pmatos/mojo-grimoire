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
where the function has some that only a keyword reaches, or is `count`, which
has a value for each. Any other function has values only for its first
parameters (`leading`). -/
def fillers (ps : List Formal) (filled : List (Option Nat)) : Option (List Nat × List Name) :=
  if !ps.any (·.kind == .keyword) && ps.map (·.name) != ["start", "step"] then (leading filled).map (·, []) else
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
    some (if blockFunctions.contains f then f else givenCallee given f, order.filterMap (values[·]?))
  | [ps], [] => match bindArgs ps names with
    | .error why => some (misboundCallee why, values)
    | .ok _ => none
  -- No form of `range` takes four arguments.
  | _, [] => some (if f == "range" then (f, values ++ List.replicate 4 (.bool false))
      else (noMatchName f, values))

/-- The form and the arguments of a call of `split` on a text (#1820) with the
arguments `values`, some of them given by the names `names`: a separator and
a limit. `None` for the separator, by its name or before a limit given by its
own, leaves it out. Other names give a form that the arguments do not fit. It gives
none when both are computed and the limit comes first, since the model passes
the separator first. -/
def bindSplit (names : List (Option Name)) (values : List Expr) : Option (Name × List Expr) := do
  let isNone (e : Expr) := e matches .place (.var "None")
  match names, values with
  | [some "sep"], [s] =>
    return if isNone s then (splitMethod false false, []) else (splitMethod true false, [s])
  | [some "maxsplit"], [m] => return (splitMethod false true, [m])
  | [some "maxsplit", some "sep"], [m, s] =>
    guard (m matches .int _ || s matches .str _ || isNone s)
    return if isNone s then (splitMethod false true, [m]) else (splitMethod true true, [s, m])
  | [some "sep", some "maxsplit"], [s, m] | [none, some "maxsplit"], [s, m] =>
    return if isNone s then (splitMethod false true, [m]) else (splitMethod true true, [s, m])
  | _, _ => return (splitMethod false false, values)

/-- What stands for `StaticString` called with bytes for the keyword `x`. -/
def staticBytes (x : Name) : Name := "$static_" ++ x

/-- The callee and the arguments of a call of `print` or `String`, `f`, whose
arguments `values` are given by the names `names`: the arguments in the order
of the text, after the layout that says which are `sep` and `end`. A
literal `flush` changes nothing that a program sees, and any other is
outside the subset, which none stands for. `String(unsafe_from_utf8=b)` is a
conversion of the bytes `b`, and so is that of `StringSpan`, which takes no
other keyword (#1820), and `String(unsafe_from_utf8_ptr=p)` one of the bytes at
the pointer `p` up to a zero one (#2086). -/
def bindText (f : Name) (names : List (Option Name)) (values : List Expr) :
    Option (Name × List Expr) := do
  if f == "StringSpan" || f == "StringSlice" then
    let [some x] := names | return (noMatchName f, values)
    return if decodeKeywords.contains x then (stringCallee (shownBytes x), values) else (noMatchName f, values)
  if let ("StaticString", [some x], [e]) := (f, names, values) then
    -- What the bytes of a variable are taken from, its type does not say.
    guard (decodeKeywords.contains x && !(e matches .place _))
    return (staticBytes x, values)
  guard (f == "print" || f == "String")
  if let ("String", [some "unsafe_from_utf8_ptr"], [e]) := (f, names, values) then
    return (foreignString, [.method (heldForeign e) bytesAtMethod []])
  if let ("String", [some x]) := (f, names) then
    if decodeKeywords.contains x || x == lossyKeyword then return (stringCallee (textFunctionName x), values)
  let known := if f == "print" then ["sep", "end", "flush"] else ["sep", "end"]
  if let some x := names.findSome? fun n => n.filter (!known.contains ·) then
    return (if f == "print" then misboundCallee (.unexpected x) else noMatchName f, values)
  let given := (names.zip values).filter fun (n, e) => !(n == some "flush" && e matches .bool _)
  guard (given.all (·.1 != some "flush"))
  let place (x : Name) := given.findIdx? (·.1 == some x)
  pure (f, TextLayout.mark { sep := place "sep", stop := place "end" } :: given.map (·.2))

end MojoGrimoire.Parse
