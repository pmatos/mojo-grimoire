import MojoGrimoire.Parse.Declaration
import MojoGrimoire.Parse.PatternLines
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.SubsetTyped
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Ref
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.BuildSource
import MojoGrimoire.Parse.DTypeSource
import MojoGrimoire.Parse.HasherSource
import MojoGrimoire.Parse.IndexerSource
import MojoGrimoire.Parse.LengthSource
import MojoGrimoire.Parse.MathTraits
import MojoGrimoire.Parse.SliceKinds
import MojoGrimoire.Comptime.Expand
import MojoGrimoire.Parse.OpenTypeLines
import MojoGrimoire.Parse.CaseErrors
import MojoGrimoire.Parse.KeepIf

/-!
The constructs outside the subset that the model covers (#180).

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. Every exclusion is
temporary, since the goal is a model of the whole of Mojo, and only the
human adds a construct to the list on `docs/decisions/semantics-subset.md`.
These constructs are on it today, each a ruling or a decision page puts
outside the subset:

- a string literal except as a message in `raise` or `Error` (#974), or an
  argument to the standard library's `print` (#250);
- the uses of ranges that still depend on other features
  (#239), identified by the types of their operands;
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
- a member of `List` or of an array whose types the model lacks
  (#911, #912), found by `MojoGrimoire.Parse.typedOutsideSubset`.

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
anything but `out` parameters with its shape, `noMain`.

Whether `print` is the standard library's depends on the names in
scope. A variable, parameter, struct or function named `print` makes the
statement a call of it. A destructor's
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
of a function type that the subset covers: it has no `ref` parameter, and
returns no reference. Which of several functions of a name it is follows from
the type expected of it. -/
def thinValue (prog : Program) (x : Name) : Bool :=
  (prog.funs.filter (·.name == x)).all fun fd => fd.origin.isNone && fd.params.all (·.conv != .ref)

/-- Whether `e` is a call of an element, `fs[0](x)`, and no instance of a
generic function of the program or of the library, `alloc[Int](…)`, and no call that gives a function its
origins, `f[origin_of(a)](a)`. -/
def callsElement (prog : Program) : Expr → Bool
  | .callValue _ (.place (.index (.var g) _)) _ =>
    (prog.generics.lookup g).isNone && !prog.imported.contains g && (Check.refOrigins prog g).isEmpty
  | _ => false

mutual
/-- The first construct outside the subset in the place `p`, where the
names `vs` are in scope: one in its indices. -/
def Place.outside (prog : Program) (vs : List Name) : Place → Option String
  | .var _ => none
  | .field p _ => Place.outside prog vs p
  | .index p i => Place.outside prog vs p <|> Expr.outside prog vs i
  | .transferred p => Place.outside prog vs p
  | .deref _ e => (if callsElement prog e then some outsideValueCall else none) <|> Expr.outside prog vs e

/-- The target `p` of an assignment: a name is none, since the checker
rejects a declaration there; another place as usual. -/
def Place.outsideTarget (prog : Program) (vs : List Name) : Place → Option String
  | .var _ => none
  | p => Place.outside prog vs p

/-- The first construct outside the subset in the expression `e`, in the
order of its text, where the names `vs` are in scope. A quoted literal
is in the subset (#238), and so is a function called with type arguments
written (`explicitCall`, #1333). -/
def Expr.outside (prog : Program) (vs : List Name) : Expr → Option String
  | .int _ | .num _ | .bool _ | .str _ => none
  | .place (.var x) =>
    if funValue prog vs x && !thinValue prog x then some (outsideFunValue x) else none
  | .place p | .transfer p | .copy p => Place.outside prog vs p
  | .call _ args => Expr.listOutside prog vs args
  | .method p _ args => Place.outside prog vs p <|> Expr.listOutside prog vs args
  | .unary _ a => Expr.outside prog vs a
  | .binary _ a b => Expr.outside prog vs a <|> Expr.outside prog vs b
  | .list _ es => Expr.listOutside prog vs es
  | .listInit (.fn _ r _) (e :: es) =>
    if (appliedGeneric? r).isNone then some outsideFnListInit
    else Expr.outside prog vs e <|> Expr.listOutside prog vs es
  | .listInit _ es => Expr.listOutside prog vs es
  | .withDrops e _ _ _ | .temp _ e => Expr.outside prog vs e
  | .funRef _ => none
  | .callValue _ (.place (.index (.var _) i)) args =>
    Expr.outside prog vs i <|> Expr.listOutside prog vs args
  | .callValue _ c args => Expr.outside prog vs c <|> Expr.listOutside prog vs args

/-- The first construct outside the subset in the expressions `es`. -/
def Expr.listOutside (prog : Program) (vs : List Name) : List Expr → Option String
  | [] => none
  | e :: es => Expr.outside prog vs e <|> Expr.listOutside prog vs es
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
declaration in its block, not in its own initializer. -/
def Stmt.outside (prog : Program) (vs : List Name) (k : Nat) :
    Stmt → Except (Nat × String) (Nat × List Name)
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => pure (k + 1, vs)
  | .decl x _ init => do
    foundIn k (init.bind (Expr.outside prog vs))
    pure (k + 1, x :: vs)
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
  | .print args => do foundIn k (Expr.listOutside prog vs args); pure (k + 1, vs)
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

/-- The first construct outside the subset of the program `raw`, whose
functions and methods are `declared`, and `bodies` with the lines of their
statements, in the order of the file. Within the two walks of the bodies an
unsupported loop takes precedence over its own iterable and body on the same
line. -/
def programOutside (raw : Program) (bodies : List (Declared × List Nat)) (declared : List Declared) :
    Option Outside :=
  let syntaxBody := outsideSubset raw bodies
  let body := match typedOutsideSubset raw bodies with
    | some (l, .loopHeader) => Outside.first (some ⟨l, outsideFor⟩) syntaxBody
    | some (l, .expression m) => Outside.first syntaxBody (some ⟨l, m⟩)
    | none => syntaxBody
  -- The types that the library declares, such as tuples, count as declared.
  let named := declared.map fun d => { d with decl := FunDecl.withTuples raw d.decl }
  Outside.first (outSelfOutside declared)
    (Outside.first (overloadOutside (writtenTuples raw) named [] named)
      body)

/-- The functions and the methods of the program `prog`, as if each were
declared on the line `line`. -/
def declaredOn (line : Nat) (prog : Program) : List Declared :=
  let one (owner : Option Name) (fd : FunDecl) : Declared := { owner, line, decl := fd, raises := fd.raises }
  prog.funs.map (one none) ++ prog.structs.flatMap fun sd =>
    (sd.replacedInits ++ sd.init.toList ++ sd.methods).map (one (some sd.name))

/-- The line of the first code of compile time, whose tokens are `toks`: a
word `comptime` that names no method, a call of `materialize`, of `conforms_to` or of `rebind`,
a use of `type_of` or of `reflect`, or else the first declaration of `ds` with a default value that
must be computed (#1689), or the first line when only parameters in brackets
are such code (#1814), that of a vector type with such code in its
brackets, that of a type argument that needs it (`appliedArgumentLine`), or that
of a type as a subject, of a member with no type or of braces with names (`typeSubjectLine`, `expectedMemberLine`,
`namedBracesLine`). -/
def comptimeLine (prog : Program) (ds : List Declared) (toks : List Token) : Option Nat :=
  let names (t : Tok) : Bool := t == .ident "def" || t == .sym "."
  let calls (t : Tok) : Bool := [.sym "(", .sym "[", .sym "."].contains t
  let before := (.newline : Tok) :: toks.map (·.tok)
  let after := (toks.map (·.tok)).drop 1 ++ [.newline]
  let first := (toks.zip (before.zip after)).find? fun (t, b, a) => !names b &&
    (t.tok == .ident "comptime" || (["materialize", "conforms_to", "rebind", typeOfWord, "reflect", "Reflected"].any (t.tok == .ident ·) && calls a))
  nestedLine 0 false .newline toks <|> first.map (·.1.line) <|> computedDefaultLine prog ds <|>
    openVectorLine toks <|> openTypeLine prog [] toks <|> appliedArgumentLine (prog.generics.map (·.1)) toks <|>
    typeSubjectLine prog toks <|> expectedMemberLine prog .newline toks <|> namedBracesLine [] .newline toks <|>
    if Comptime.usesComptime prog || passesOrigins prog toks || writesTypeExpression prog toks then some 1 else none

/-- The program `raw`, as parsed from the tokens `toks`, with the declarations
of the library that read what surrounds it (`withInput`), and its functions
`bodies` with their lines, and the names of those declarations. -/
def withLibrary (toks : List Token) (raw : Program) (bodies : List (Declared × List Nat)) :
    Program × List (Declared × List Nat) × List Name :=
  let names (p : Program) := p.structs.map (·.name) ++ p.funs.map (·.name)
  let (whole, bodies) := withInput toks raw bodies
  let whole := withSliceKinds toks (withMathTraits toks (withLength toks (withIndexer toks (withHasher toks (withDType toks whole)))))
  (whole, bodies, (names whole).filter (!(names raw).contains ·))

/-- The construct outside the subset of the program `p`, which stands for one
whose compile-time code starts on the line `line`, but for the declarations of
the library named in `library`. -/
def comptimeOutside (line : Nat) (library : List Name) (p : Program) : Option String :=
  let ds := (declaredOn line p).filter fun d => !library.contains (d.owner.getD d.decl.name)
  (programOutside p (ds.map (·, [])) ds).map (·.message)

/-- The program of the subset that `raw` is, as parsed from the tokens `toks`
with `bodies` and `declared` (`parseTokens`), and with the declarations of the
library that read what surrounds it (`withLibrary`), or its first construct outside
the subset (`programOutside`). The separate checks of type applications and
declarations retain their priority on a tie. A program with compile-time code
is first replaced by the one without it that runs as it does
(`MojoGrimoire.Comptime.expand`); a construct outside the subset is then
reported where such code first stands. Nested functions are replaced too. -/
def subsetProgram (toks : List Token) (raw : Program) (bodies : List (Declared × List Nat))
    (declared : List Declared) : Except ReadError Program := do
  let (raw, bodies, library) := withLibrary toks raw bodies
  let raw ← (withCases (withKeepIf raw)).mapError .rejected
  if let some line := comptimeLine raw declared toks then
    match Comptime.expand (comptimeOutside line library) (withBuildSources toks raw) with
    | .ok prog => return inferRaw prog
    | .error (.rejected r) => throw (.rejected r)
    | .error (.outside what) => throw (.outside ⟨line, what⟩)
  let applied := (shadowApplication raw toks).map fun (l, m) => (⟨l, m⟩ : Outside)
  if let some o := Outside.first applied (programOutside raw bodies declared) then throw (ReadError.outside o)
  pure (inferRaw raw)

/-- Parses the text of a `.mojo` file into a program of the subset, as
`parse` does, unless it has a syntax error, a construct outside the subset or
an error of its compile-time code (`subsetProgram`). The file is the module
`module`, or `main` when none is given. -/
def parseSubset (source : String) (module : Option String := none) : Except ReadError Program := do
  let (raw, bodies, declared) ← (parseLines source).mapError ReadError.syntax
  subsetProgram (← (lex source).mapError ReadError.syntax) { raw with modules := module.toList } bodies declared

end MojoGrimoire.Parse
