import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Keywords

/-!
The patterns of a `match`, as the parser leaves them (#1810).

A `match` stays as written until the type of its subject is known, since
what a pattern tests depends on it. Until then it is a statement of the
core calculus under conditions that no program can write, with its patterns
as calls of callees that no program can name:

- `match e:` is an `if` of `$match(e)` whose first block holds one `if` of
  `$of(p)` for each case;
- `if case p = e:` and `while case p = e:` are an `if` and a loop of
  `$ifcase(p, e)`;
- `guard c else:` and `guard case p = e else:` are an `if` of `$guard(c)`
  or `$guardcase(p, e)` with an empty first block.

The names that a pattern binds are declared by statements of their own, at
the start of the block that sees them, or right after a `guard case`. The
`i`th name is bound to `$part(i)`, and the pattern says with `$name(i)`
which part that is. So every pass that follows the scopes of names sees an
ordinary declaration. The condition of a case, `if c`, comes after them, as
the statement `$when(c)`.
-/

namespace MojoGrimoire.Core

/-- How a pattern binds a name: `a` to a reference that cannot change its
part, `ref a` to one that can, and `var a` to a variable of its own. -/
inductive BindingKind where
  | plain
  | ref
  | var
  deriving DecidableEq, Repr

/-- The callee that stands for the part of the subject to which a name of
this kind is bound. -/
def BindingKind.part : BindingKind → Name
  | .plain => "$part"
  | .ref => "$refpart"
  | .var => "$varpart"

/-- The callee that stands for a name of this kind in its pattern. -/
def BindingKind.callee : BindingKind → Name
  | .plain => "$name"
  | .ref => "$refname"
  | .var => "$varname"

/-- The word that a pattern writes before a name of this kind. -/
def BindingKind.keyword : BindingKind → String
  | .plain => ""
  | .ref => "ref "
  | .var => "var "

/-- The kinds of names. -/
def BindingKind.all : List BindingKind := [.plain, .ref, .var]

/-- How a name of a pattern gets its value: as a reference to its part, which
through the name can change or not, by a copy of the part into a variable of
its own, or as a variable that already holds the part, which moved out of the
subject. -/
inductive BindingWay where
  | refers (fixed : Bool)
  | copies
  | taken
  deriving DecidableEq, Repr

/-- The elements of a sequence that the `*` of a list pattern stands for: from
the index `start` up to the index that `stop` gives, or up to its end. -/
structure Rest where
  start : Nat
  stop : Option Expr

/-- What a name of a pattern stands for: its number and kind, the place of
its part and the type of that. `element` holds when a name for the part is a
use of the subject: one for an element, or for what a case holds, and not for
the whole or a field alone. When `rest` is given, the name stands for those
elements of the sequence at that place, whose type is `ty`. `owned` holds when
the match owns the subject, and `made` when the place is a hidden variable for a
new value, which the pattern read for this part alone. -/
structure Part where
  index : Nat
  kind : BindingKind
  place : Place
  ty : Ty
  element : Bool
  way : BindingWay := .copies
  rest : Option Rest := none
  owned : Bool := false
  made : Bool := false

/-- The kind and the number of the name that the pattern `p` is, if it is one. -/
def patternName? : Expr → Option (BindingKind × Nat)
  | .call f [.int (.ofNat i)] => (BindingKind.all.find? (·.callee == f)).map (·, i)
  | _ => none

/-- The statement that declares `x`, the `i`th name of a pattern. -/
def bindName (k : BindingKind) (x : Name) (i : Nat) : Stmt :=
  let e : Expr := .call k.part [.int i]
  match k with
  | .var => .decl x .unknown (some e)
  | _ => .refDecl x e

/-- The kind and the name that the statement `s` declares, if it stands for
a name of a pattern (`bindName`). -/
def binderOf? : Stmt → Option (BindingKind × Name)
  | .decl x .unknown (some (.call "$varpart" _)) => some (.var, x)
  | .refDecl x (.call "$part" _) => some (.plain, x)
  | .refDecl x (.call "$refpart" _) => some (.ref, x)
  | _ => none

/-- The names that the statements at the start of `b` declare for a
pattern, and the statements after them. -/
def binders (b : List Stmt) : List (BindingKind × Name) × List Stmt :=
  let (names, rest) := b.span fun s => (binderOf? s).isSome
  (names.filterMap binderOf?, rest)

/-- The condition of a case that starts the statements `b`, if one does, and
the statements after it. -/
def caseCondition (b : List Stmt) : Option Expr × List Stmt :=
  match b with
  | .expr (.call "$when" [c]) :: rest => (some c, rest)
  | b => (none, b)

/-- The pattern `x = p` of the field `x` of a struct. -/
def fieldPattern (x : Name) (p : Expr) : Expr := .call ("$field " ++ x) [p]

/-- The field that the callee `f` names, if it is that of a `fieldPattern`. -/
def patternField? (f : Name) : Option Name :=
  if f.startsWith "$field " then some (f.drop 7).toString else none

/-- What is wrong with a pattern, or with a case that stands for a value: it
cannot match a value of the type (`pattern`), it asks for the case or the
field `name` that the type `ty` lacks (`member`), it takes the value or the
type `name` for the type of a pattern (`value`, `type`), no type says of
which one it is a case (`untyped`), it binds a reference to a new value
(`unreferable`), it uses a new value that is gone (`unset`), it is a list
pattern for the type `ty`, which has a length but no subscript (`unindexed`), it
takes several elements of a sequence that has no slices (`unsliced`), it is braces
that no initializer of the type `ty` takes (`unfit`), or it leaves a parameter of the
function `name` open (`unbound`). -/
inductive CaseFault where
  | pattern (what : String)
  | member (ty name : Name)
  | value (name : Name)
  | type (name : Name)
  | untyped
  | unreferable
  | unset
  | unindexed (ty : Name)
  | unsliced
  | unfit (ty : Name)
  | unbound (name : Name)
  deriving DecidableEq, Repr, Inhabited

/-- The callee whose call the program is rejected for, because of the fault:
inference puts it where the pattern or the case stands. -/
def CaseFault.callee : CaseFault → Name
  | .pattern what => "$reject/pattern/" ++ what
  | .member t x => "$reject/member/" ++ t ++ "/" ++ x
  | .value x => "$reject/value/" ++ x
  | .type x => "$reject/type/" ++ x
  | .untyped => "$reject/untyped"
  | .unreferable => "$reject/unreferable"
  | .unset => "$reject/unset"
  | .unindexed t => "$reject/unindexed/" ++ t
  | .unsliced => "$reject/unsliced"
  | .unfit t => "$reject/unfit/" ++ t
  | .unbound f => "$reject/unbound/" ++ f

/-- The fault that a call of the callee `f` stands for, if it is one of
`CaseFault.callee`. -/
def caseFault? (f : Name) : Option CaseFault :=
  match f.splitOn "/" with
  | ["$reject", "pattern", what] => some (.pattern what)
  | ["$reject", "member", t, x] => some (.member t x)
  | ["$reject", "value", x] => some (.value x)
  | ["$reject", "type", x] => some (.type x)
  | ["$reject", "untyped"] => some .untyped
  | ["$reject", "unreferable"] => some .unreferable
  | ["$reject", "unset"] => some .unset
  | ["$reject", "unindexed", t] => some (.unindexed t)
  | ["$reject", "unsliced"] => some .unsliced
  | ["$reject", "unfit", t] => some (.unfit t)
  | ["$reject", "unbound", f] => some (.unbound f)
  | _ => none

/-- The callee that marks the end of a block that no way may reach, that of a
`guard`. -/
def fallsCall : Name := "$falls"

/-- Whether the callee `f` heads a statement that takes a pattern, or a
`guard`. -/
def isMatchHead (f : Name) : Bool :=
  ["$match", "$ctmatch", "$of", "$ifcase", "$guard", "$guardcase"].contains f

/-- A type with cases, an `enum` or a `union`: its name, whether it is a
`union`, and the names of its cases in order, each with whether parentheses
follow it. The struct of its name holds which case a value has, as the number
of the case, and what each case of a `union` holds (`caseField`). A static
method of the case's name makes a value of it (`madeBy`). -/
structure CaseType where
  name : Name
  union : Bool
  cases : List (Name × Bool) := []
  origin : Name := ""
  deriving BEq, Repr

/-- Whether a program writes the type `t` as `x` in a pattern, which leaves out
its parameters. -/
def CaseType.isNamed (t : CaseType) (x : Name) : Bool := t.name == x || t.origin == x

/-- The field that tells which case a value has. -/
def tagField : Name := "$case"

/-- The start of the names of the fields that hold what a value of a type
with cases holds, each a list of at most one element. -/
def heldPrefix : Name := "$held"

/-- Whether the field `f` holds a value for its struct in a hidden list of
at most one element. -/
def isHeldField (f : Name) : Bool := f.startsWith heldPrefix

/-- Whether `f` is a field that holds a value of a case. No two parts of a
value are told apart by such fields, as none are by the elements of a list. -/
def isCaseField (f : Name) : Bool := f.startsWith (heldPrefix ++ ".")

/-- The value of a `union` in which the place lies, if it is part of what a case
holds: references to two such parts are references to that value (#1810). -/
def caseHolder? : Place → Option Place
  | .field p f => caseHolder? p <|> if isCaseField f then some p else none
  | .index p _ | .transferred p => caseHolder? p
  | .var _ | .deref .. => none

/-- The field that holds the `i`th value of the case `c`. -/
def caseField (c : Name) (i : Nat) : Name := heldPrefix ++ "." ++ c ++ "." ++ toString i

/-- Whether the field `f` holds the `i`th value of the case `c`, for some `i`. -/
def isFieldOfCase (c f : Name) : Bool :=
  match f.splitOn "." with
  | [p, d, _] => p == heldPrefix && d == c
  | _ => false

/-- The callee of `.c`, a case of the type that is expected where it stands,
whose argument is its name, and that of `.c(…)`, whose other arguments are
what the case holds. -/
def caseOfExpected (parens : Bool) : Name := if parens then "$expected()" else expectedMember

/-- The callee that makes a value of a type with cases from the number of its
case and what the case holds. -/
def makeCall : Name := "$make"

/-- The body of the static method that makes a value of the `k`th case of a
type from `held`: its parameters, each moved. What a declaration writes that no
case can hold stands in the place of the parameter (`caseValue`). -/
def makerBody (k : Nat) (held : List Expr) : List Stmt := [.ret (some (.call makeCall (.int k :: held)))]

/-- What the declaration of a case with the body `b` holds (`makerBody`). -/
def heldBy? : List Stmt → List Expr
  | [.ret (some (.call "$make" (_ :: held)))] => held
  | _ => []

/-- The key under which a program keeps the decorators written before the `k`th
case of the type `t`, which takes none. -/
def caseKey (t : Name) (k : Nat) : Name := "case " ++ t ++ "." ++ toString k

/-- Whether `b` is the body of the static method that stands for a case
(`makerBody`). -/
def isMakerBody (b : List Stmt) : Bool := b matches [.ret (some (.call "$make" _))]

/-- The name of the `i`th value of a case, from 1, which its declaration does
not name. -/
def payloadName (i : Nat) : Name := "payload" ++ toString i

end MojoGrimoire.Core
