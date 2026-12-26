import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Core.Conditional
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

/-- What the call of the method `m` with the arguments `args` passes when nothing
declares `m`: the values alone. `fromkeys` of a dictionary has the parameters
`keys` and `value`, and takes nothing when the arguments do not bind to them. -/
def unboundValues (m : Name) (args : List Expr) : List Expr :=
  let (names, values) := (args.map splitKeyword).unzip
  -- A variant's `set` has two initializers of its value (`variantCall?`).
  if (m == "set" || m.startsWith "set[") && names != [some "value"] then args else
  if m != "fromkeys" || names.all (·.isNone) then values else
  match names, values with
  | [some "value", some "keys"], [v, k] => [k, v]
  | [x, some "value"], _ => if x.all (· == "keys") then values else []
  | _, _ => []

/-- What a call passes for a parameter: the argument at a place in the text, or
the number that the library gives a parameter that is left out. -/
inductive Filler where
  | given (i : Nat)
  | value (e : Expr)

/-- What fills the parameters `ps` up to the last that a call gives an argument, by
the place of each in the text (`bindArgs`). It is none when one before that is left
out whose value the model does not know. -/
def leading (ps : List Formal) (filled : List (Option Nat)) : Option (List Filler) :=
  let upTo := (filled.reverse.dropWhile (·.isNone)).length
  ((filled.take upTo).zip ps).mapM fun
    | (some i, _) => some (.given i)
    | (none, ⟨_, _, some (.int n)⟩) => some (.value (.int n))
    | _ => none

/-- The arguments that fill the parameters `ps`, by the place of each in the
text (`bindArgs`), and the names of the parameters that the last of them fill
where the function has some that only a keyword reaches, or is `count`, which
has a value for each. Any other function has values only for its first
parameters (`leading`). -/
def fillers (ps : List Formal) (filled : List (Option Nat)) : Option (List Filler × List Name) :=
  if !ps.any (·.kind == .keyword) && ps.map (·.name) != ["start", "step"] then (leading ps filled).map (·, []) else
  let given := filled.zip ps
  let front := given.takeWhile fun (i, p) => i.isSome && p.kind != .keyword
  let rest := (given.drop front.length).filterMap fun (i, p) => i.map (·, p.name)
  some ((front.filterMap (·.1) ++ rest.map (·.1)).map .given, rest.map (·.2))

/-- The call `e` with its arguments, in the order of the parameters, evaluated in
the order `turns` of the text; `e` itself when that is empty. -/
def inTextOrder (turns : List Nat) (e : Expr) : Expr :=
  if turns.isEmpty then e else .call turnedLibrary [e, .list .int (turns.map fun i => Expr.int (Int.ofNat i))]

/-- The callee `g` that a call of the assert `f` at the place `place` has: one with that
place too (`givenCallee`), unless the arguments do not bind. -/
def placedCallee (f g : Name) (place : String) : Name :=
  let (given, h) := givenNames g
  if h == f then givenCallee ((placeMark ++ place) :: given) f else g

/-- The callee and the arguments of a call of `f`, whose overloads have the
parameters `cs`, with the values `values` given by the names `names`, and the
places of the arguments in the text (`inTextOrder`) when that order differs
from that of the parameters in what the call does, as `turned` tells. It gives
none for a call whose parameters the model does not name. -/
def bindParameters (cs : List (List Formal)) (f : Name) (names : List (Option Name))
    (values : List Expr) (turned : List Nat → Bool) : Option (Name × List Expr × List Nat) :=
  let found := cs.filterMap fun ps => (bindArgs ps names).toOption.map (ps, ·)
  match cs, found with
  | [], _ => none
  | _, (ps, filled) :: _ => do
    let (order, given) ← fillers ps filled
    let places := order.filterMap fun | .given i => some i | .value _ => none
    let turns := if !turned places then [] else
      order.map fun | .given i => i | .value _ => values.length
    let filler : Filler → Option Expr
      | .given i => values[i]?
      | .value e => some e
    some (if blockFunctions.contains f then f else if names == [some uninitLength] then unsetResize else givenCallee given f, order.filterMap filler, turns)
  | [ps], [] => match bindArgs ps names with
    | .error why => some (misboundCallee why, values, [])
    | .ok _ => none
  -- No form of `range` takes four arguments.
  | _, [] => some (if f == "range" then (f, values ++ List.replicate 4 (.bool false), [])
      else (noMatchName f, values, []))

/-- `bindParameters` for a call that may hold its place (`placeKeyword`). With no other name
its arguments stay as they are. -/
def bindLibrary (cs : List (List Formal)) (f : Name) (names : List (Option Name))
    (values : List Expr) (turned : List Nat → Bool) : Option (Name × List Expr × List Nat) := do
  let (places, rest) := (names.zip values).partition (·.1 == some placeKeyword)
  let [(_, .str place)] := places | bindParameters cs f names values turned
  let (names, values) := rest.unzip
  let (g, values, turns) ← if names.all (·.isNone) then some (f, values, []) else bindParameters cs f names values turned
  pure (placedCallee f g place, values, turns)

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
of the text, after the layout that says which are `sep` and `end`. What
`flush` is changes nothing that a program sees: its value, a `Bool`, is computed
in its turn, and an empty text on that of the value before stands for it. `String(unsafe_from_utf8=b)` is a
conversion of the bytes `b`, and so is that of `StringSpan`, which takes no
other keyword (#1820), and `String(unsafe_from_utf8_ptr=p)` one of the bytes at
the pointer `p` up to a zero one (#2086). -/
def bindText (f : Name) (names : List (Option Name)) (values : List Expr) :
    Option (Name × List Expr) := do
  if f == "StringSpan" || f == "StringSlice" then
    let [some x] := names | return (noMatchName f, values)
    return if decodeKeywords.contains x then (stringCallee (shownBytes x), values) else (noMatchName f, values)
  if f == "StaticString" && names.any (·.any fun x => !decodeKeywords.contains x) then return (noMatchName f, values)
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
  let given : List (Option Name × Expr) := (names.zip values).filter fun (n, e) => !(n == some "flush" && e matches .bool _)
  let place (x : Name) := given.findIdx? (·.1 == some x)
  let flush := place "flush"
  -- The text for `flush` joins that of the last value, whatever stands between them.
  let last := given.countP (·.1.isNone)
  let given : List (Option Name × Expr) := match flush with
    | some i => given.set i (some "flush", Expr.call (functionName "flush" [Print.tyText .bool]) ((given[i]?).map (·.2)).toList)
    | none => given
  pure (f, TextLayout.mark { sep := place "sep", stop := place "end", joined := if last == 0 || flush.isNone then [] else [last] } :: given.map (·.2))

/-- The arguments `args` of a search in a list without the position where it stops
when that is `None`, which is its end. -/
def withoutStop (args : List Expr) : List Expr :=
  (args.zipIdx.filter fun (a, i) =>
    let (x, e) := splitKeyword a
    !((e matches .place (.var "None") | .call "$none" []) && (x == some "stop" || x.isNone && i == 2))).map (·.1)

/-- Whether the call `p.m()` on a number `p` of type `t` lacks the arguments that the
method `m` takes, if the model names its parameters. A literal has no `__hash__`. -/
def lacksArguments (p : Place) (t : Ty) (m : Name) : Bool :=
  (t matches .int | .num _ | .bool) && !(libraryMethod t m).isEmpty &&
    !(m == "__hash__" && p matches .deref _ (.int _) | .deref _ (.num (.literal _)))

end MojoGrimoire.Parse
