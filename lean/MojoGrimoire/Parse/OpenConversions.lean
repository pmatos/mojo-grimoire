import MojoGrimoire.Check.Generics
import MojoGrimoire.Parse.TargetNames

/-!
Conversions by an `@implicit` initializer with parameters in brackets (#1917).

`def __init__[A: Writable](out self, x: A)` converts a value of each type that
has the traits. The program has one initializer for each such type, which it needs
only where a value of it is converted, and only inference finds these places. So
inference puts a marked call there (`openConversion?`), and the compile-time
pass declares the initializers that such calls ask for
(`MojoGrimoire.Comptime.settleConversions`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The key in `Program.defaults` of what is known of the `@implicit`
initializers with parameters in brackets of the struct `s`. -/
def openInitsKey (s : Name) : Name := s ++ ".$from"

/-- A place among the `@implicit` initializers of a struct that none has: the
struct has some with parameters in brackets too. -/
def openInitPlace : Nat := 1000000

/-- What `Program.defaults` holds for an initializer that converts a value of
any type with the traits `bounds`, or, without these, of types that only a call
of it tells: they have the form `t`. -/
def openInitEntry (bounds : Option (List Name)) (t : Ty) : Name × Expr :=
  ("open", match bounds with
    | some ks => .call "$bounds" (ks.map .str)
    | none => .call "$types" [.list t []])

/-- What `Program.defaults` holds for the type `u`, whose values no initializer with
parameters in brackets converts. -/
def refusedEntry (u : Ty) : Name × Expr := ("none", .list u [])

/-- What it holds for the type `u`, whose values two such initializers convert equally well. -/
def tiedEntry (u : Ty) : Name × Expr := ("tied", .list u [])

/-- What the name of the call starts with that stands for a conversion by an initializer
that is not declared yet. -/
def convertMark : Name := "$convert "

/-- Whether the type `u` has the traits that the entry `e` (`openInitEntry`) names, if it
names some, as a value of an argument does (`valueLacks`). -/
def hasBounds (prog : Program) (u : Ty) : Expr → Bool
  | .call "$bounds" ks => ks.all fun
    | .str k => conformsTo prog u k && !valueLacks u k
    | _ => false
  | _ => false

/-- The type that stands for the literal `e` where it converts by an initializer that takes the type of its
literals, as `s: StringLiteral` does (#1740): each literal asks for an initializer of its own. -/
def literalAsked? : Expr → Option Ty
  | .str s => some (.str s)
  | .int n => some (.struct s!"IntLiteral[{n}]")
  | _ => none

/-- The literal that such a type stands for. -/
def askedLiteral? : Ty → Option Expr
  | .str s => some (.str s)
  | .struct s => do
    let n ← s.dropPrefix? "IntLiteral["
    (← n.toString.dropSuffix? "]").toString.toInt?.map .int
  | _ => none

/-- What `Program.defaults` holds for the literal of the type `u` (`literalAsked?`) that the initializer named by
its parameter `tag` converts. -/
def madeEntry (tag : Name) (u : Ty) : Name × Expr := (tag, .list u [])

/-- The conversion of the literal `e` to the struct `sd`, as a marked call, where one of its initializers with
parameters in brackets takes the type of such literals and none is declared for this one. -/
def literalConversion? (prog : Program) (sd : StructDecl) (u : Ty) (e : Expr) : Option (Name × Param × List Expr) := do
  let asked ← literalAsked? e
  let entries ← prog.defaults.lookup (openInitsKey sd.name)
  let kind := if e matches .str _ then "StringLiteral" else "IntLiteral"
  guard (!entries.contains (refusedEntry asked) && !entries.contains (tiedEntry asked))
  guard (entries.any fun (x, t) => x == "open" && match t with
    | .call "$types" [.list (.struct s) _] => s.startsWith kind
    | _ => false)
  pure (convertMark ++ sd.name, ⟨.read, "x", u⟩, [.list asked []])

/-- Whether a list literal of `n` elements of the type `u` would give a value of the type `t`. -/
def takesListLiteral (u : Ty) (n : Nat) (t : Ty) : Bool :=
  let element (v : Ty) := v == u || v == .unknown || u == .int && v.isNum
  match t with
  | .list v => element v
  | .array v _ => element v
  | .num _ => n == 1 && element t
  | _ => false

/-- How many of the `@implicit` initializers of the struct `sd` a list literal of `n` elements of the type `u`
fits, where the struct is expected: those that take the types `plain`, or else one with parameters in brackets.
The literal is then no value of the type that the initializer takes, so that no initializer matches. -/
def literalInits (prog : Program) (sd : StructDecl) (plain : List Ty) (u : Ty) (n : Nat) : Nat :=
  let open_ := ((prog.defaults.lookup (openInitsKey sd.name)).getD []).filterMap fun (x, e) => if x == "open" then some e else none
  let written := plain.countP (takesListLiteral u n)
  if written > 0 then written else if (open_.countP fun
    | .call "$types" [.list t _] => (match t with | .list _ | .array .. => true | _ => false)
    | e => hasBounds prog (.array u n) e) == 1 then 1 else 0

/-- The conversion of a value of the type `u` to the struct `sd` by an initializer
with parameters in brackets, as a marked call, where one may fit: it takes any type that
has its traits, or the types that it takes are not known here. -/
def openConversion? (prog : Program) (sd : StructDecl) (u : Ty) : Option (Name × Param × List Expr) := do
  guard (sd.implicitInits.contains openInitPlace && u != .unknown && u != .struct sd.name)
  let entries ← prog.defaults.lookup (openInitsKey sd.name)
  guard (!entries.contains (refusedEntry u) && !entries.contains (tiedEntry u))
  let open_ := (entries.filter (·.1 == "open")).map (·.2)
  let fits := open_.filter (hasBounds prog u)
  guard (!fits.isEmpty || open_.any fun e => e matches .call "$types" _)
  pure (convertMark ++ sd.name, ⟨.read, "x", u⟩, [.list u []])

/-- The conversions of `Expr.visit` that the expression `e` asks for: the struct and the type of the
value. -/
def askedBy (e : Expr) : Option (StateM (List (Name × Ty)) Expr) :=
  match e with
  | .call f [_, .list u []] => (f.dropPrefix? convertMark).map fun s => do
    modify ((s.toString, u) :: ·)
    pure e
  | _ => none

/-- The conversions that the statement `s` asks for outside the blocks that it
holds. -/
def Stmt.ownConversions (s : Stmt) : List (Name × Ty) := ((Stmt.visit askedBy s).run []).2

mutual
/-- The conversions that the statement `s` asks for (`openConversion?`). -/
def Stmt.conversions : Stmt → List (Name × Ty)
  | .ifElse c a b => Stmt.ownConversions (.expr c) ++ Stmt.blockConversions a ++ Stmt.blockConversions b
  | .whileLoop c body => Stmt.ownConversions (.expr c) ++ Stmt.blockConversions body
  | s => Stmt.ownConversions s

/-- The conversions that the statements `body` ask for. -/
def Stmt.blockConversions : List Stmt → List (Name × Ty)
  | [] => []
  | s :: rest => Stmt.conversions s ++ Stmt.blockConversions rest
end

/-- The conversions that the program asks for, each once. -/
def askedConversions (prog : Program) : List (Name × Ty) :=
  let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
    (writtenBodies sd) ++ sd.deinit.toList ++ sd.methods.map (·.body)
  (bodies.flatMap Stmt.blockConversions).eraseDups
where
  /-- The bodies of the initializers of `sd`. -/
  writtenBodies (sd : StructDecl) : List (List Stmt) := (sd.init.toList ++ sd.replacedInits).map (·.body)

end MojoGrimoire.Parse
