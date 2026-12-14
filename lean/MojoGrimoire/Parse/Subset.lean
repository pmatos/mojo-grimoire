import MojoGrimoire.Parse.Declaration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.SubsetTyped
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Ref

/-!
The constructs outside the subset that the model covers (#180).

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. Every exclusion is
temporary, since the goal is a model of the whole of Mojo, and only the
human adds a construct to the list on `docs/decisions/semantics-subset.md`.
These constructs are on it today, each a ruling or a decision page puts
outside the subset:

- a string literal anywhere but as an argument of a call of the standard
  library's `print`, a statement or a value, also written `_ = print(…)`
  (#250): the Phase 1 subset has no string type, and `print` alone takes
  string literals;
- a call of the standard library's `range` anywhere but as the one
  argument of `List[T](…)`, by the ruling of 2026-11-19 on #121;
- some uses of a function of the program as a value, by the ruling of
  2026-11-30 on #197 (#409), which the ruling of 2026-12-10 on #418
  narrows: its name with `^`, a subscript, a field or a method, tracked
  by #932 and #933, and the value of a function that has an
  overload, a `ref` parameter or a reference result (`thinValue`). Its
  bare name is the function as a value, and an assignment's target is
  `immutablePlace` (#431). `List[T](…)` of a function type `T`, with
  arguments, is outside too: Mojo gives its elements a type that the
  subset does not have (`outsideFnListInit`, #969);
- two functions, or two methods of one struct, of one name that the
  compiler takes as overloads, by the same ruling (#408), where the model
  does not resolve their calls yet (#417): overloads of `print`, `len` or
  `range`, of a method that the language calls by an operator, a
  subscript, a test, a call of a value, a construction or a copy;
- `List[…]` or `Array[…]` where the program declares a struct of that name,
  which the compiler rejects because the struct takes no type arguments
  (#452). The naming decision is #452's, which leaves the application
  unmodelled until its own issue reads it, and the compiler's message
  "'List' has no free parameters" has no class in the model;
- a compile-time member of a value, until compile-time parameters are
  modelled, by the ruling of 2026-12-11 on #977.
- a member of `List` or of an array whose types the model lacks, and a
  call that may raise in a function that does not, by the rulings of
  2026-12-10 on #911, which the ruling on #912 extends to an array, and
  on #938, which the types find (`MojoGrimoire.Parse.typedOutsideSubset`).

The compiler takes two declarations of one name as overloads unless their
parameters, but `out` ones, match in order, in type and in the kind of
their convention: `imm` and `mut` are one kind, `var` and `deinit` one
other, and `ref` a third, and their results do not tell them apart
(`Declared.distinct`): a match is "redefinition of function … with
identical signature", or "cannot overload on return type" or "on argument
conventions", which keeps the checker's error. An `__init__` that repeats the synthesized initializer
of a `@fieldwise_init` struct is rejected too, with "'S' has an explicitly
declared fieldwise initializer", and keeps the checker's `duplicate`, by
a rule of its own (`MojoGrimoire.Check.repeatsFieldwise`, #449). An
`__init__` that is an overload of the synthesized one is not excluded yet:
the parser keeps the last `__init__` alone, in place of the synthesized
one (#417). A free `main` takes no overloads, nor a destructor, a
name that is also a struct's, a field's of the method's struct, or a
method of a struct declared twice, which the compiler rejects; nor do
declarations of which one the compiler rejects alone: a parameter name
repeated, a type that is not one of the program, such as `Self` outside a
struct, `List[None]` or a function, two `out` parameters or one with a
result, a `deinit` parameter outside a method or of another type than its
struct's, an instance method without a receiver of the struct's type,
an `__init__` without `out self`, an origin that names no
parameter passed as a location, or an operator method of the wrong number
of operands. A later free function of the name of an earlier one that is
no overload of it, a second `main` included, is rejected where the first
of its name stands: as a redefinition, or a second `main` that takes
anything but `out` parameters with its shape, `noMain` (#852).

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

/-- Whether the name `x`, where the names `vs` are in scope, is a function
of the program `prog` used as a value: no variable or parameter in scope
hides it. -/
def funValue (prog : Program) (vs : List Name) (x : Name) : Bool :=
  !vs.contains x && (MojoGrimoire.Check.findFun prog x).isSome

/-- Whether the function `x` of the program, used as a value, has a value
of a function type that the subset covers: it has no overload, no `ref`
parameter, and returns no reference. -/
def thinValue (prog : Program) (x : Name) : Bool :=
  match prog.funs.filter (·.name == x) with
  | [fd] => fd.origin.isNone && fd.params.all (·.conv != .ref)
  | _ => false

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
`List[T](…)`, or of a method `__init__` (`TypedScope.rangeOutside`), may be a call of `range`, whose own arguments are checked,
and a call of the standard library's `print`, whichever value it is, may
have string literals as arguments. -/
def Expr.outside (prog : Program) (vs : List Name) : Expr → Option String
  | .int _ | .bool _ => none
  | .str _ => some outsideString
  | .place (.var x) =>
    if funValue prog vs x && !thinValue prog x then some (outsideFunValue x) else none
  | .place p | .transfer p | .copy p => Place.outside prog vs p
  | .call f args =>
    if f == "range" && stdRange prog vs then some outsideRange
    else if f == "print" && MojoGrimoire.Check.builtinPrint prog && !vs.contains "print" then
      Expr.listOutsidePrint prog vs args
    else Expr.listOutside prog vs args
  | .method p "__init__" [.call "range" args] => Place.outside prog vs p <|> Expr.listOutside prog vs args
  | .method p _ args => Place.outside prog vs p <|> Expr.listOutside prog vs args
  | .unary _ a => Expr.outside prog vs a
  | .binary _ a b => Expr.outside prog vs a <|> Expr.outside prog vs b
  | .list _ es => Expr.listOutside prog vs es
  | .listInit (.fn ..) (_ :: _) => some outsideFnListInit
  | .listInit _ [.call "range" args] => Expr.listOutside prog vs args
  | .listInit _ es => Expr.listOutside prog vs es
  | .withDrops e _ _ _ | .temp _ e => Expr.outside prog vs e
  | .funRef _ => none
  | .callValue _ c args => Expr.outside prog vs c <|> Expr.listOutside prog vs args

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
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => pure (k + 1, vs)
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
    | none => do foundIn k (Expr.outside prog vs e)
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
  | .whileLoop (.call forHeader [source]) body => do
    let .call "range" args := source | throw (k, outsideFor)
    unless stdRange prog vs do throw (k, outsideFor)
    foundIn k (Expr.listOutside prog vs args)
    pure (← Stmt.blockOutside prog vs (k + 1) body, vs)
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
destructor in that order, as declared, with the lines of its
statements. -/
def outsideSubset (prog : Program) : List (Declared × List Nat) → Option Outside
  | [] => none
  | (d, lines) :: rest => FunDecl.outside prog d.decl lines <|> outsideSubset prog rest

/-- The first free function with an `out` parameter named `self`: the
compiler accepts it, and the specification leaves the form out. -/
def outSelfOutside (ds : List Declared) : Option Outside :=
  ds.findSome? fun d =>
    if d.owner.isNone && d.decl.params.any (fun p => p.conv == .out && p.name == "self") then
      some ⟨d.line, outsideOutSelf⟩
    else none

/-- The first overload of the program `prog` outside the subset, in the
order of its file: the declaration, after those `seen`, that repeats a
name of the declarations `all` that are overloads (`overloads`) whose
calls the model does not resolve (`resolvedName`), reported at the line
of its `def`. Each name is decided once, at its first repeat. -/
def overloadOutside (prog : Program) (all : List Declared) :
    List Declared → List Declared → Option Outside
  | _, [] => none
  | seen, d :: rest =>
    let ds := all.filter d.sameName
    if seen.countP d.sameName == 1 && overloads prog d ds &&
        !resolvedName d.owner d.decl.name then
      some ⟨d.line, outsideOverload d.owner d.decl.name⟩
    else overloadOutside prog all (d :: seen) rest

/-- Parses the text of a `.mojo` file into a program of the subset, as
`parse` does, unless it has a syntax error or a construct outside the
subset, which is checked on the program as parsed, but for the members
that depend on a receiver type and the calls that may raise, which the types find
(`typedOutsideSubset`). -/
def parseSubset (source : String) : Except ReadError Program := do
  let (raw, bodies, declared, bound) ← (parseLines source).mapError ReadError.syntax
  let toks ← (lex source).mapError ReadError.syntax
  let applied := (shadowApplication raw toks).map fun (l, m) => (⟨l, m⟩ : Outside)
  let found := Outside.first applied (Outside.first (outSelfOutside declared)
    (Outside.first (overloadOutside raw declared [] declared)
      (Outside.first (outsideSubset raw bodies) (typedOutsideSubset raw declared bodies bound))))
  if let some o := found then throw (ReadError.outside o)
  pure (inferRaw raw)

end MojoGrimoire.Parse
