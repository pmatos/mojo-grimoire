import MojoGrimoire.Parse.Parser
import MojoGrimoire.Core.AnyTrait

/-!
The `Writer` and `Hasher` parameters of a function (#1333, #1770, #2056).

A parameter of type `Some[Writer]`, or of a type parameter whose only bound
is `Writer` and that no other parameter has, in a function with no others,
takes any writer: `def write_to(self, mut w: Some[Writer])` and
`def write_to[W: Writer](self, mut w: W)` are the same. Its type is one of
its own (`writerTy`), which has what the trait promises and no more, and the
function is not generic: what a call writes goes to the writer that the
parameter names, whichever its type.
A parameter of type `Some[K & L]` with other traits is of a type parameter
without a name, which only the argument gives (`someName`, #1814).

In a file that imports `Hasher`, a parameter with that trait in either form
is likewise one of any hasher (`hasherTy`), the library's or one that the
program declares.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The type of a parameter whose type parameter has the only bound `Writer`,
or that is declared `Some[Writer]`: any writer. -/
def writerTy : Ty := .struct writerName

/-- The type of a parameter whose type parameter has the only bound `Hasher`,
or that is declared `Some[Hasher]`: any hasher. -/
def hasherTy : Ty := .struct anyHasherName

/-- The name of the type of a parameter declared `Some[K & L]` with the traits
`ks`, until the program is one without such code. -/
def someName (ks : List Name) : Name := s!"Some[{" & ".intercalate ks}]"

/-- The traits of the type named `s`, if that is `Some[K & L]` (`someName`). -/
def someBounds? (s : Name) : Option (List Name) :=
  if s.startsWith "Some[" && s.endsWith "]" then some (((s.drop 5).dropEnd 1).toString.splitOn " & ") else none

/-- Reads `Some[K & L]` where a parameter's type starts, if it is next: any
writer (`writerTy`) for `Some[Writer]`, a hasher for
`Some[Hasher]`, and the type `someName` for other traits. `TString` alone is that of any t-string, when the file imports it. -/
def someType : P (Option Ty) := do
  if (← peek) == some (.ident templateTrait) && (← peek2) != some (.sym "[") && (← get).imports.contains templateTrait then
    let _ ← next
    return some (.struct (someName [templateTrait]))
  unless (← peek) == some (.ident "Some") && (← peek2) == some (.sym "[") do return none
  let _ ← next
  let _ ← next
  let k ← name
  let mut ks := [k]
  while (← peek) == some (.sym "&") do
    let _ ← next
    ks := ks ++ [← name]
  expectSym "]"
  if ks.length > 1 then
    if ks.contains "Hasher" then fail "a `Some` parameter of `Hasher` and another trait"
    return some (.struct (someName ks))
  if k == "Hasher" then return some (if (← get).imports.contains k then hasherTy else .struct k)
  pure (some (if k == "Writer" then writerTy else .struct (someName [k])))

/-- Whether `Some[def(…) -> T]` is next: a parameter that takes what the function
type inside alone does. -/
def atSomeFunction : P Bool :=
  return ((← get).toks.take 3).map (·.tok) == [.ident "Some", .sym "[", .ident "def"]

/-- The tokens of the block that is the first of `toks`, `depth` blocks being open, with what
stands before it. -/
def bodyTokens : Nat → List Token → List Token
  | _, [] => []
  | depth, t :: rest => match t.tok with
    | .indent _ => t :: bodyTokens (depth + 1) rest
    | .dedent => if depth ≤ 1 then [t] else t :: bodyTokens (depth - 1) rest
    | .newline => if depth == 0 && !(rest.head?.any (·.tok matches .indent _)) then [t] else t :: bodyTokens depth rest
    | _ => t :: bodyTokens depth rest

/-- The parameters `ps` and type parameters `tps` of a function. When each of its
type parameters has the only bound `Writer` and is that of one parameter, these
parameters are ones of any writer (`writerTy`), and the function has no type
parameters, unless its `body` names one or a parameter owns its writer. The
same holds for `Hasher`, if it is among the `imports` of the file. -/
def writerParams (imports : List Name) (ps : List Param) (tps : List (Name × List Name)) (body : List Token := []) :
    List Param × List (Name × List Name) :=
  let single (tp : Name × List Name) : Bool := tp.2 == ["Writer"] && ps.countP (·.ty == .struct tp.1) == 1 &&
    !ps.any (fun p => p.ty == .struct tp.1 && p.conv == .owned) && !body.any (·.tok == .ident tp.1)
  let writers := if tps.all single then tps.map (·.1) else []
  let hashes (bounds : List Name) : Bool := bounds == ["Hasher"] && imports.contains "Hasher"
  let hashers := (tps.filter (hashes ·.2)).map (·.1)
  (ps.map fun p => if writers.any (p.ty == .struct ·) then { p with ty := writerTy }
      else if hashers.any (p.ty == .struct ·) then { p with ty := hasherTy } else p,
   tps.filter fun tp => !writers.contains tp.1 && !hashes tp.2)

/-- The tokens `toks` of the body of a function whose parameters of any writer
have the type parameters `ws`: a parameter of one of these types that a function
in the body has is of any writer as well (`someType`). -/
def writersInside (ws : List Name) : List Token → List Token
  | t :: w :: stop :: rest =>
    let typed := t.tok == .sym ":" && ws.any (w.tok == .ident ·) && [.sym ",", .sym ")"].contains stop.tok
    if typed then t :: ([.ident "Some", .sym "[", .ident "Writer", .sym "]"].map fun k => { w with tok := k }) ++
        writersInside ws (stop :: rest)
    else t :: writersInside ws (w :: stop :: rest)
  | toks => toks

end MojoGrimoire.Parse
