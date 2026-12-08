import MojoGrimoire.Parse.Infer
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Ref

/-!
The constructs outside the subset that the model covers (#180).

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. Every exclusion is
temporary, since the goal is a model of the whole of Mojo, and only the
human adds a construct to the list on `docs/decisions/semantics-parser.md`.
Five constructs are on it today, each a ruling or a decision page puts
outside the subset:

- a string literal anywhere but as an argument of a call of the standard
  library's `print`, a statement or a value, also written `_ = print(…)`
  (#250): the Phase 1 subset has no string type, and `print` alone takes
  string literals;
- a call of the standard library's `range` anywhere but as the one
  argument of `List[T](…)`, by the ruling of 2026-11-19 on #121;
- the statements `break` and `continue`, wherever they stand, by the
  ruling of 2026-11-22 on #268, until #276 supports them after #96's flow
  parts. The parser reads each as a call of a callee of its name
  (`loopExits`), which no function or struct of a program has, since both
  are keywords;
- a function of the program used as a value, any use of its name but a
  call of it, by the ruling of 2026-11-30 on #197 (#409), but an
  assignment's target is `immutablePlace` (#431);
- two functions, or two methods of one struct, of one name that the
  compiler takes as overloads, by the same ruling (#408).

The compiler takes two declarations of one name as overloads unless their
parameters, but `out` ones, match in order, in type and in the kind of
their convention: `imm` and `mut` are one kind, `var` and `deinit` one
other, and `ref` a third. Names and results are not compared: a match is
"redefinition of function … with identical signature", or "cannot
overload on return type" or "on argument conventions", which keeps the
checker's error. An `__init__` that repeats the synthesized initializer
of a `@fieldwise_init` struct is rejected too, with "'S' has an explicitly
declared fieldwise initializer", and keeps the checker's `duplicate`, by
a rule of its own (`MojoGrimoire.Check.repeatsFieldwise`, #449). An
`__init__` that is an overload of the synthesized one is not excluded yet:
the parser keeps the last `__init__` alone, in place of the synthesized
one (#417). Where an `out` parameter is involved, the compiler
accepts some matches, by rules not yet settled (#417), and they keep the
checker's error too. A free `main` takes no overloads, nor a destructor, a
name that is also a struct's, a field's of the method's struct, or a
method of a struct declared twice, which the compiler rejects; nor do
declarations of which one the compiler rejects alone: a parameter name
repeated, a type that is not one of the program, such as `Self` outside a
struct, `List[None]` or a function, two `out` parameters or one with a
result, a `deinit` one but on a method's parameter of its struct's type, an
`out self` but on `__init__`, a method whose first parameter is not its
`self`, an `__init__` without `out self`, an origin that names no
parameter passed as a location, or an operator method of the wrong number
of operands.

Whether `print` and `range` are the standard library's needs the names in
scope: a variable, parameter, struct or function named `print` makes the
statement a call of it, whose string arguments are outside the subset
(#176, #244), and one named `range` hides `range` (#176). A destructor's
body has `self` alone in scope. This needs no types, so it runs on the
program as parsed, before inference, which rewrites `p += e` and a `print`
statement that is a call. Docstrings are skipped and are no string
literals.

A free function with an `out` parameter named `self` is outside the
subset too: the compiler reads it as an out parameter, and the
specification leaves the form out. The program is outside the subset wherever the construct stands, whatever
other error it has: the check reports the first construct in the order of
the file, at the line where the statement that holds it starts, or for an
overload at the line of the `def` that repeats the name, and the driver
prints `outside the subset: line N: MESSAGE` and exits with 3.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A construct outside the subset: the line where the statement that
holds it starts, and what the construct is. -/
structure Outside where
  line : Nat
  message : String
  deriving DecidableEq, Repr

/-- Why the text of a `.mojo` file is no program of the subset: a syntax
error, or a construct outside the subset. -/
inductive ReadError where
  | syntax (e : SyntaxError)
  | outside (o : Outside)
  deriving DecidableEq, Repr

/-- What a string literal outside a call of `print` is. -/
def outsideString : String := "a string literal outside `print`"

/-- What a free function with an `out` parameter named `self` is. -/
def outsideOutSelf : String := "a free function with an `out` parameter named `self`"

/-- What a call of the standard library's `range` outside `List[T](…)` is. -/
def outsideRange : String := "a call of `range` outside `List[T](...)`"

/-- What the statement `break` or `continue`, named `k`, is. -/
def outsideLoopExit (k : Name) : String := s!"a `{k}` statement"

/-- What the function `f` of the program used as a value is. -/
def outsideFunValue (f : Name) : String := s!"the function `{f}` used as a value"

/-- What a second function of the name `f`, or a second method of the
struct `s`, is when the two are overloads. -/
def outsideOverload : Option Name → Name → String
  | none, f => s!"an overloaded function `{f}`"
  | some s, f => s!"an overloaded method `{s}.{f}`"

/-- Whether the name `x`, where the names `vs` are in scope, is a function
of the program `prog` used as a value: no variable or parameter in scope
hides it. -/
def funValue (prog : Program) (vs : List Name) (x : Name) : Bool :=
  !vs.contains x && (MojoGrimoire.Check.findFun prog x).isSome

/-- The statement `break` or `continue` that the expression `e` on a line
of its own stands for, as the parser reads it, if it is one. -/
def loopExit : Expr → Option String
  | .call k [] => if loopExits.contains k then some (outsideLoopExit k) else none
  | _ => none

/-- Whether a call of `range`, where the names `vs` are in scope, calls the
standard library's: no variable or parameter in scope has that name, and
nor does a struct or a function of the program `prog`, as the checker
decides (`MojoGrimoire.Check.builtinRange`). -/
def stdRange (prog : Program) (vs : List Name) : Bool :=
  MojoGrimoire.Check.builtinRange prog "range" && !vs.contains "range"

mutual
/-- The first construct outside the subset in the place `p`, where the
names `vs` are in scope: a function of the program as its root, or one in
its indices. -/
def Place.outside (prog : Program) (vs : List Name) : Place → Option String
  | .var x => if funValue prog vs x then some (outsideFunValue x) else none
  | .field p _ => Place.outside prog vs p
  | .index p i => Place.outside prog vs p <|> Expr.outside prog vs i
  | .transferred p => Place.outside prog vs p

/-- The target `p` of an assignment: a name is none, since the checker
rejects a declaration there (#431); another place as usual. -/
def Place.outsideTarget (prog : Program) (vs : List Name) : Place → Option String
  | .var _ => none
  | p => Place.outside prog vs p

/-- The first construct outside the subset in the expression `e`, in the
order of its text, where the names `vs` are in scope. The one argument of
`List[T](…)` may be a call of `range`, whose own arguments are checked,
and a call of the standard library's `print`, whichever value it is, may
have string literals as arguments. -/
def Expr.outside (prog : Program) (vs : List Name) : Expr → Option String
  | .int _ | .bool _ => none
  | .str _ => some outsideString
  | .place p | .transfer p | .copy p => Place.outside prog vs p
  | .call f args =>
    if f == "range" && stdRange prog vs then some outsideRange
    else if f == "print" && MojoGrimoire.Check.builtinPrint prog && !vs.contains "print" then
      Expr.listOutsidePrint prog vs args
    else Expr.listOutside prog vs args
  | .method p _ args => Place.outside prog vs p <|> Expr.listOutside prog vs args
  | .unary _ a => Expr.outside prog vs a
  | .binary _ a b => Expr.outside prog vs a <|> Expr.outside prog vs b
  | .list _ es => Expr.listOutside prog vs es
  | .listInit _ [.call "range" args] => Expr.listOutside prog vs args
  | .listInit _ es => Expr.listOutside prog vs es
  | .withDrops e _ _ _ | .temp _ e => Expr.outside prog vs e

/-- The first construct outside the subset in the expressions `es`. -/
def Expr.listOutside (prog : Program) (vs : List Name) : List Expr → Option String
  | [] => none
  | e :: es => Expr.outside prog vs e <|> Expr.listOutside prog vs es

/-- The first construct outside the subset in the arguments `es` of a call
of the standard library's `print`, a statement or a value: its string
literals are arguments that `print` writes, and each other argument is
checked as any expression. -/
def Expr.listOutsidePrint (prog : Program) (vs : List Name) : List Expr → Option String
  | [] => none
  | .str _ :: es => Expr.listOutsidePrint prog vs es
  | e :: es => Expr.outside prog vs e <|> Expr.listOutsidePrint prog vs es
end

/-- Fails with the construct `found`, if any, of the statement whose index
is `k`. -/
def foundIn (k : Nat) : Option String → Except (Nat × String) Unit
  | some m => throw (k, m)
  | none => pure ()

mutual
/-- Walks the statement `st`, whose index is `k`, where the names `vs` are
in scope: fails with the index of the statement that holds the first
construct outside the subset, and the construct, or gives the index of the
statement after `st` and those it holds, and the names in scope after it.
A variable declared with `var` or bound with `ref` is in scope after its
declaration in its block, not in its own initializer. The arguments of a
call of the standard library's `print`, a statement or a value, may be
string literals, also in `_ = print(…)`, which is the statement (#250),
unless a variable in scope, or a struct or a function of the program,
named `print` makes it a call (#244). -/
def Stmt.outside (prog : Program) (vs : List Name) (k : Nat) :
    Stmt → Except (Nat × String) (Nat × List Name)
  | .pass | .drop _ | .dropIfPresent _ => pure (k + 1, vs)
  | .decl x _ init => do foundIn k (init.bind (Expr.outside prog vs)); pure (k + 1, x :: vs)
  | .refDecl x e => do foundIn k (Expr.outside prog vs e); pure (k + 1, x :: vs)
  | .assign p e => do
    foundIn k (Place.outsideTarget prog vs p <|> Expr.outside prog vs e)
    pure (k + 1, vs)
  | .expr e => do
    let aug := match e with
      | .call f [.place p, rhs] => if augOps.any (·.1 == f) then some (p, rhs) else none
      | _ => none
    match aug with
    | some (p, rhs) => do
      foundIn k (Place.outsideTarget prog vs p <|> Expr.outside prog vs rhs)
    | none => do foundIn k (loopExit e <|> Expr.outside prog vs e)
    pure (k + 1, vs)
  | .discard (.call "print" args) | .print args => do
    foundIn k (Expr.listOutside prog vs
      (if vs.contains "print" || !MojoGrimoire.Check.builtinPrint prog then args
        else args.filter (!· matches .str _)))
    pure (k + 1, vs)
  | .discard e => do foundIn k (Expr.outside prog vs e); pure (k + 1, vs)
  | .ifElse c a b => do
    foundIn k (Expr.outside prog vs c)
    let k' ← Stmt.blockOutside prog vs (k + 1) a
    pure (← Stmt.blockOutside prog vs k' b, vs)
  | .whileLoop c body => do
    foundIn k (Expr.outside prog vs c)
    pure (← Stmt.blockOutside prog vs (k + 1) body, vs)
  | .ret value => do foundIn k (value.bind (Expr.outside prog vs)); pure (k + 1, vs)

/-- Walks the statements `b` of a block, from the index `k`, as
`Stmt.outside` does, and gives the index after them. -/
def Stmt.blockOutside (prog : Program) (vs : List Name) (k : Nat) :
    List Stmt → Except (Nat × String) Nat
  | [] => pure k
  | st :: rest => do
    let (k', vs') ← Stmt.outside prog vs k st
    Stmt.blockOutside prog vs' k' rest
end

/-- The first construct outside the subset in the body of the function
`fd`, whose parameters are in scope, at the line where its statement
starts: `lines` gives the line of each statement of the body, in the
order that `Stmt.blockOutside` walks them. -/
def FunDecl.outside (prog : Program) (fd : FunDecl) (lines : List Nat) : Option Outside :=
  match Stmt.blockOutside prog (fd.params.map (·.name)) 0 fd.body with
  | .error (k, m) => some ⟨lines.getD k 0, m⟩
  | .ok _ => none

/-- The first construct outside the subset of the program `prog`, in the
order of its file: `bodies` gives each function, method, initializer and
destructor in that order, with the lines of its statements. -/
def outsideSubset (prog : Program) : List (FunDecl × List Nat) → Option Outside
  | [] => none
  | (fd, lines) :: rest => FunDecl.outside prog fd lines <|> outsideSubset prog rest

/-- The first free function with an `out` parameter named `self`: the
compiler accepts it, and the specification leaves the form out. -/
def outSelfOutside (ds : List Declared) : Option Outside :=
  ds.findSome? fun d =>
    if d.owner.isNone && d.decl.params.any (fun p => p.conv == .out && p.name == "self") then
      some ⟨d.line, outsideOutSelf⟩
    else none

/-- The kind of the convention `c` that tells overloads apart: the compiler
takes `imm` and `mut` as one, and `var` and `deinit` as one. -/
def overloadKind : Conv → Conv
  | .mutable => .read
  | .deinit => .owned
  | c => c

/-- The type `t` in the declaration `d`, with `Self` replaced by its struct
for a method. -/
def Declared.ty (d : Declared) (t : Ty) : Ty :=
  (d.owner.map (Ty.withSelf · t)).getD t

/-- What tells the declaration `d` from another of its name: the type, with
`Self` replaced by its struct, and the kind of convention of each of its
parameters but the `out` ones. -/
def Declared.signature (d : Declared) : List (Ty × Conv) :=
  (d.decl.params.filter (·.conv != .out)).map fun p => (d.ty p.ty, overloadKind p.conv)

/-- Whether the declarations `a` and `b` are of one name in one scope. -/
def Declared.sameName (a b : Declared) : Bool :=
  a.owner == b.owner && a.decl.name == b.decl.name

/-- Whether the first parameter of the declaration `d` is the `self` that
the compiler requires of a method of its struct: `out self` for
`__init__`; for any other method a `self` of another convention, or an
`out self` that returns nothing and is followed by a parameter of the
struct's type, which the compiler takes for its self argument. A free
function has none to check. -/
def Declared.selfValid (d : Declared) : Bool :=
  match d.owner, d.decl.params.head? with
  | none, _ => true
  | some _, none => false
  | some s, some p =>
    p.name == "self" && d.ty p.ty == .struct s &&
      (if d.decl.name == "__init__" then p.conv == .out
       else p.conv != .out ||
         (d.decl.result == .noneType &&
           (d.decl.params.tail.head?.any fun q => d.ty q.ty == .struct s) == true))

/-- Whether the compiler takes the declaration `d` of the program `prog`
alone, before it compares it with another of its name: its parameters have
distinct names; its parameters and its result have types of the program
(`MojoGrimoire.Check.validTy`), which `Self` outside a struct, `List[None]`
and a function are not; it has one `out` parameter at most, and none with
a result; a `deinit` parameter only as a method, of its struct's type; a later
`out self` only in `__init__`; a method's `self` (`selfValid`); an origin
that names parameters passed as locations (`MojoGrimoire.Check.checkOrigin`);
and an operator method's number of operands
(`MojoGrimoire.Check.operatorMisfit`). Where the checker is stricter than
the compiler here, the name keeps the checker's error, never exit 3. -/
def Declared.valid (prog : Program) (d : Declared) : Bool :=
  let ps := d.decl.params
  let r := d.decl.result
  decide (ps.map (·.name)).Nodup &&
    ps.all (MojoGrimoire.Check.validTy prog <| d.ty ·.ty) &&
    (r == .noneType || MojoGrimoire.Check.validTy prog (d.ty r)) &&
    ps.countP (·.conv == .out) ≤ 1 &&
    (r == .noneType || !ps.any (·.conv == .out)) &&
    ps.all (fun p => p.conv != .deinit || d.owner.any (d.ty p.ty == .struct ·)) &&
    (d.decl.name == "__init__" || !ps.tail.any fun p => p.conv == .out && p.name == "self") &&
    d.selfValid &&
    (MojoGrimoire.Check.checkOrigin prog d.decl (Thunk.pure false) matches .ok _) &&
    (d.owner.isNone || (MojoGrimoire.Check.operatorMisfit d.decl).isNone)

/-- The struct of the program `prog` whose `__init__` the declaration `d`
is, when that struct is `@fieldwise_init` (#449). -/
def Declared.fieldwiseOf (prog : Program) (d : Declared) : Option StructDecl :=
  match d.owner with
  | some s =>
    if d.decl.name == "__init__" then
      (MojoGrimoire.Check.findStruct prog s).filter (·.fieldwiseInit)
    else none
  | none => none

/-- Whether the declaration `d`, an initializer of the `@fieldwise_init`
struct `sd`, repeats the synthesized one, with `Self` replaced by its
struct (`MojoGrimoire.Check.repeatsFieldwise`). -/
def Declared.repeatsFieldwise (sd : StructDecl) (d : Declared) : Bool :=
  MojoGrimoire.Check.repeatsFieldwise sd
    { d.decl with params := d.decl.params.map fun p => { p with ty := d.ty p.ty } }

/-- Whether the declarations `ds` of the name of `d`, in its scope, are
overloads that the compiler takes, in the program `prog`: each is valid
(`Declared.valid`), no two have one signature, none repeats the
initializer that `@fieldwise_init` synthesizes, and the name is no free
`main`, no struct's, no destructor's and no field's of the method's struct,
which no struct of the program declares twice. -/
def overloads (prog : Program) (d : Declared) (ds : List Declared) : Bool :=
  let f := d.decl.name
  let clash := match d.owner with
    | none => f == "main" || (MojoGrimoire.Check.findStruct prog f).isSome
    | some s => f == "__deinit__" || f == "__del__" ||
      (prog.structs.filter (·.name == s)).length > 1 ||
      ((MojoGrimoire.Check.findStruct prog s).bind (MojoGrimoire.Check.fieldTy · f)).isSome
  let repeated := (d.fieldwiseOf prog).any fun sd => ds.any (·.repeatsFieldwise sd)
  !clash && !repeated && ds.all (·.valid prog) && decide (ds.map (·.signature)).Nodup

/-- The first overload of the program `prog`, in the order of its file:
the declaration, after those `seen`, that repeats a name of the
declarations `all` that are overloads, reported at the line of its `def`.
Each name is decided once, at its first repeat. -/
def overloadOutside (prog : Program) (all : List Declared) :
    List Declared → List Declared → Option Outside
  | _, [] => none
  | seen, d :: rest =>
    if seen.countP d.sameName == 1 && overloads prog d (all.filter d.sameName) then
      some ⟨d.line, outsideOverload d.owner d.decl.name⟩
    else overloadOutside prog all (d :: seen) rest

/-- The construct of `a` and `b` that comes first in the file, `a` on the
same line. -/
def Outside.first : Option Outside → Option Outside → Option Outside
  | some a, some b => if b.line < a.line then some b else some a
  | a, b => a <|> b

/-- Parses the text of a `.mojo` file into a program of the subset, as
`parse` does, unless it has a syntax error or a construct outside the
subset, which is checked before inference. -/
def parseSubset (source : String) : Except ReadError Program := do
  let (raw, bodies, declared) ← (parseLines source).mapError ReadError.syntax
  let found := Outside.first (outSelfOutside declared)
    (Outside.first (overloadOutside raw declared [] declared) (outsideSubset raw bodies))
  if let some o := found then throw (ReadError.outside o)
  pure (inferRaw raw)

end MojoGrimoire.Parse
