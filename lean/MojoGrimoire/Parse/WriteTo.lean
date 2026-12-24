import MojoGrimoire.Parse.Parser
import MojoGrimoire.Core.Library

/-!
The `Writer` and `Hasher` parameters of a function (#1333, #1770).

`String` is the only type of the subset that conforms to `Writer`, so a
parameter of type `Some[Writer]`, or of a type parameter whose only bound
is `Writer`, is a `String` parameter: `def write_to(self, mut w:
Some[Writer])` and `def write_to[W: Writer](self, mut w: W)` both read as
`def write_to(self, mut w: String)`, and the function is not generic.
A parameter of type `Some[K & L]` with other traits is of a type parameter
without a name, which only the argument gives (`someName`, #1814).

A `Writer` that is a `String` has more members than `Writer` promises. So
the body may only write to such a parameter, `w.write(…)`, or pass it on
to a `write_to`, `x.write_to(w)`; any other use of it is a construct
outside the subset (`writerMisused`).

In a file that imports `Hasher`, a parameter with that trait in either form
is likewise one of the library's own hashers (`hasherTy`), which has no
member that a program can name.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The type that the parser gives a parameter declared `Some[Writer]`,
until the function's declaration makes it a `String` (`writerParams`):
no name of a struct has brackets. -/
def writerMark : Ty := .struct "Some[Writer]"

/-- The type of a parameter whose type parameter has the only bound `Hasher`,
or that is declared `Some[Hasher]`: the hashers of the standard library. -/
def hasherTy : Ty := .struct hasherName

/-- The name of the type of a parameter declared `Some[K & L]` with the traits
`ks`, until the program is one without such code. -/
def someName (ks : List Name) : Name := s!"Some[{" & ".intercalate ks}]"

/-- The traits of the type named `s`, if that is `Some[K & L]` (`someName`). -/
def someBounds? (s : Name) : Option (List Name) :=
  if s.startsWith "Some[" && s.endsWith "]" then some (((s.drop 5).dropEnd 1).toString.splitOn " & ") else none

/-- Reads `Some[K & L]` where a parameter's type starts, if it is next: the
mark of a `Writer` (`writerMark`) for `Some[Writer]`, a hasher for
`Some[Hasher]`, and the type `someName` for other traits. -/
def someType : P (Option Ty) := do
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
    if ks.any (["Writer", "Hasher"].contains ·) then fail "a `Some` parameter of `Writer` and another trait"
    return some (.struct (someName ks))
  if k == "Hasher" then return some (if (← get).imports.contains k then hasherTy else .struct k)
  pure (some (.struct (someName [k])))

/-- The parameters `ps` and type parameters `tps` of a function with each
`Writer` parameter a `String` one: a parameter of type `Some[Writer]`, or
of a type parameter whose only bound is `Writer`, which is then no longer
a type parameter of the function. The same holds for `Hasher`, if it is
among the `imports` of the file. Also the names of the `Writer` parameters. -/
def writerParams (imports : List Name) (ps : List Param) (tps : List (Name × List Name)) :
    List Param × List (Name × List Name) × List Name :=
  let writers := (tps.filter (·.2 == ["Writer"])).map (·.1)
  let isWriter (t : Ty) : Bool := t == writerMark || writers.any (t == .struct ·)
  let hashes (bounds : List Name) : Bool := bounds == ["Hasher"] && imports.contains "Hasher"
  let hashers := (tps.filter (hashes ·.2)).map (·.1)
  let isHasher (t : Ty) : Bool := hashers.any (t == .struct ·)
  (ps.map fun p => if isWriter p.ty then { p with ty := .string }
      else if isHasher p.ty then { p with ty := hasherTy } else p,
   tps.filter fun tp => tp.2 != ["Writer"] && !hashes tp.2,
   (ps.filter (isWriter ·.ty)).map (·.name))

mutual
/-- Whether the place `p` names the variable `w` anywhere. -/
def Place.mentions (w : Name) : Place → Bool
  | .var x => x == w
  | .field p _ | .transferred p => Place.mentions w p
  | .index p i => Place.mentions w p || Expr.misuses w i
  | .deref _ e => Expr.misuses w e

/-- Whether the expression `e` uses the `Writer` parameter `w` other than
by writing to it, `w.write(…)`, or passing it to a `write_to`. -/
def Expr.misuses (w : Name) : Expr → Bool
  | .place p | .transfer p | .copy p => Place.mentions w p
  | .method p m args =>
    (!(m == "write" && p == .var w) && Place.mentions w p) ||
      Expr.listMisuses (m == "write_to") w args
  | .call _ args | .list _ args | .listInit _ args => Expr.listMisuses false w args
  | .callValue _ c args => Expr.misuses w c || Expr.listMisuses false w args
  | .unary _ a | .temp _ a | .withDrops a .. => Expr.misuses w a
  | .binary _ a b => Expr.misuses w a || Expr.misuses w b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false

/-- Whether the arguments `es` misuse `w` (`Expr.misuses`); with `pass`,
an argument that is `w` itself passes it on. -/
def Expr.listMisuses (pass : Bool) (w : Name) : List Expr → Bool
  | [] => false
  | e :: es =>
    (match e with
     | .place (.var x) => !pass && x == w
     | e => Expr.misuses w e) || Expr.listMisuses pass w es
end

mutual
/-- Whether the statement `st` misuses the `Writer` parameter `w`
(`Expr.misuses`). -/
def Stmt.misuses (w : Name) : Stmt → Bool
  | .decl x _ init => x == w || init.any (Expr.misuses w)
  | .refDecl x e => x == w || Expr.misuses w e
  | .assign p e => Place.mentions w p || Expr.misuses w e
  | .expr e | .discard e => Expr.misuses w e
  | .print args => Expr.listMisuses false w args
  | .ifElse c a b => Expr.misuses w c || Stmt.blockMisuses w a || Stmt.blockMisuses w b
  | .whileLoop c body => Expr.misuses w c || Stmt.blockMisuses w body
  | .ret v => v.any (Expr.misuses w)
  | .drop p | .dropIfPresent p => Place.mentions w p
  | _ => false

/-- Whether a statement of the block `body` misuses `w`. -/
def Stmt.blockMisuses (w : Name) : List Stmt → Bool
  | [] => false
  | st :: rest => Stmt.misuses w st || Stmt.blockMisuses w rest
end

/-- What a body that misuses a `Writer` parameter is. -/
def outsideWriter : String :=
  "a `Writer` parameter used other than by `write` or passed to a `write_to`"

/-- Fails, as outside the subset, if the body `body` misuses one of the
`Writer` parameters `ws` (`Stmt.misuses`). -/
def writerMisused (ws : List Name) (body : List Stmt) : P Unit := do
  if ws.any (Stmt.blockMisuses · body) then fail s!"outside the subset: {outsideWriter}"

end MojoGrimoire.Parse
