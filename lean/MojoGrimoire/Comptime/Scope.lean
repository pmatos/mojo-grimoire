import MojoGrimoire.Check.FirstError
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Comptime.Claims
import MojoGrimoire.Parse.InferOne
import MojoGrimoire.Print.Type

/-!
What the names of compile-time code stand for, and the state of the pass that
replaces them by what they are (`MojoGrimoire.Comptime`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- What a name stands for where it is written.

A `value` is known: the expression `e`, of the type `t`, gives it wherever
it stands, with nothing to look up. A `later` constant is computed only when
something uses it, from the scope of its own declaration. A `family` is a
struct, a function or a constant that still needs arguments in brackets, but
for the parameters that are `bound` and those that are `closed`, which have
their default values (`tests/sweep/open-types/README.md`). A
`dynamic` name is a variable of the running program. A `handle` is
`reflect[t]`, a `question` a member of it that needs arguments, and `fieldTypes`
the list of the types of the fields of `t`. `types` are those that
`*Ts` stands for, and `pack` the `size` arguments that the parameter `p`, `*a: *Ts`,
takes. Where a declaration is checked for any number of them, `texts` holds
the indices that its text uses, and there is one type and one argument for each
(#1917).

In a function inside another, a variable that it captures is `held` at a place
of its own, and one that it does not capture is `uncaptured`. The name of a
function inside another stands for the function `g` of the program (`nested`). -/
inductive Meaning where
  | value (e : Expr) (t : Ty)
  | type (t : Ty)
  | traits (ks : List Name)
  | later (key : Name) (t : Ty) (e : Expr) (scope : List (Name × Meaning))
      (within : FunDecl) (wrap : List Stmt → List Stmt)
  | family (name : Name) (bound : List (Name × Meaning)) (closed : List Name)
  | handle (t : Ty)
  | question (t : Ty) (member : Name)
  | fieldTypes (t : Ty)
  | dynamic
  | types (name : Name) (ts : List Ty) (texts : List String)
  | pack (p : Param) (size : Nat) (texts : List String)
  | held (p : Place)
  | uncaptured
  | nested (g : Name)

/-- Whether `m` is a variable of the running program. -/
def Meaning.isVariable : Meaning → Bool
  | .dynamic | .held _ => true
  | _ => false

/-- Where an expression stands: the names in scope, innermost first; the
function around it, with a stub for its body; how the statements before it
stand around what follows them (`wrap`), which gives the types of the
variables; the statements that may run after the block, as the source has them
(`next`); whether it is itself computed at compile time (`static`), so
that it may use no variable and a constant in it needs no copy; the
claims that are known to hold there (`facts`); how many of the names
stand around the block (`around`); the declarations of the constants whose
values need this one (`finding`); and the variables that hold a text of the
compiler, a `StaticString` (`texts`). -/
structure Scope where
  names : List (Name × Meaning) := []
  within : FunDecl
  wrap : List Stmt → List Stmt := id
  next : List Stmt := []
  static : Bool := false
  facts : List Claim := []
  around : Nat := 0
  finding : List Name := []
  texts : List Name := []
  /-- What the types of the program do not tell of variables (`withSeen`). -/
  seen : List (Name × Ty × List Name) := []

/-- What the name `x` in a call stands for: the function of the program that a
name of a function inside another is, and otherwise `x`. -/
def Scope.real (sc : Scope) (x : Name) : Name :=
  match sc.names.lookup x with
  | some (.nested g) => g
  | _ => x

/-- The names `xs` as variables of the running program. -/
def Scope.dynamics (sc : Scope) (xs : List Name) : Scope :=
  { sc with names := xs.map (·, .dynamic) ++ sc.names }

/-- The scope after the statement `s`. -/
def Scope.after (sc : Scope) (s : Stmt) : Scope :=
  { sc with wrap := fun rest => sc.wrap (s :: rest) }

/-- Where the body of a function stands in the program: the free function at
an index, or a member of the struct at an index. -/
inductive Slot where
  | func (i : Nat)
  | init (s : Nat)
  | deinit (s : Nat)
  | method (s i : Nat)
  | replaced (s i : Nat)
  deriving DecidableEq

/-- A body that is still to be read: its place, the function as written, the
names in scope there, the claims that hold there, and its key in the source. -/
structure Task where
  slot : Slot
  source : FunDecl
  names : List (Name × Meaning)
  facts : List Claim := []
  refs : List (Name × List Place) := []
  key : Name := ""

/-- What surrounds a function inside another: the names in scope where it
stands, and the variables that the closures it may hold refer to. -/
structure Env where
  names : List (Name × Meaning) := []
  refs : List (Name × List Place) := []

/-- A parameter that a function takes beside the written ones: a variable that
the closure `closure`, which an argument holds, refers to, the one of the
number `index`. -/
structure Hidden where
  param : Name
  closure : Name
  index : Nat

/-- A variable that a closure refers to: the name of the parameter that takes
it, its convention and its type. -/
abbrev Referred := Name × Conv × Ty

/-- Why the pass stops: the program is rejected, or holds a construct outside
the subset. -/
inductive Stop where
  | rejected (r : Rejection)
  | outside (what : String)

instance : Inhabited Scope := ⟨{ within := ⟨"", [], .noneType, [], none, false⟩ }⟩

/-- The state of the pass.

`source` is the program as written and `out` what it becomes, in which a
function or a struct stands from its first use on, its bodies stubs until
their tasks are done. In the pass that checks every declaration, `checking`
holds, an unknown value stays unknown, and an error is a mark in the program,
so that it takes its turn among the other errors. -/
structure State where
  source : Program
  checking : Bool
  /-- Whether the pass asks if a call fits one of several declarations (`chooseRival`). -/
  choosing : Bool := false
  /-- Whether the program is what stands before a syntax error. -/
  cut : Bool := false
  out : Program := { structs := [], funs := [] }
  /-- The bodies that the run reaches, the next one first. -/
  pending : List Task := []
  /-- The places of the bodies being read. -/
  reading : List Slot := []
  /-- The methods that nothing calls so far: the struct of `out`, the name, and
  the index in the struct of `source`. -/
  uncalled : List (Name × Name × Nat) := []
  /-- For each struct of `out`, by its name, the struct of `source` that it is
  and what its parameters in brackets stand for. -/
  structs : List (Name × Name × List (Name × Meaning)) := []
  /-- The names of the functions and structs of `out` that have parameters in
  brackets, by what they are and the values of those. -/
  instances : List (String × Name) := []
  /-- What the constants computed so far are, by their keys. -/
  computed : List (Name × Meaning) := []
  /-- The declarations that `typeWhere` last gave a type among, ready for the
  next expression. They only save time: of a program that grew, only
  the new declarations are made ready. -/
  ready : Option Parse.Ready := none
  /-- The last types that `tell` declared, each with the structs of `out` then. -/
  told : List (Ty × List StructDecl × Program × Ty) := []
  /-- The constants being computed. -/
  open_ : List Name := []
  /-- The errors that stand in the program, by the names that mark them. -/
  marks : List (Name × CheckError) := []
  fresh : Nat := 0
  /-- The normal forms of the unknown values, by the names of the functions
  that stand for them. -/
  norms : List (Name × Norm) := []
  /-- The names of those functions, by the texts of the values. -/
  symbols : List (String × Name) := []
  /-- The unknown sizes of arrays, by the texts of their values. -/
  sizes : List (String × Nat) := []
  /-- The values of `DType` that are not known, by their normal forms: the
  number type with the index of one stands for it. -/
  dtypes : List (String × Expr) := []
  /-- The statements that check what stands before the current one. -/
  extra : List Stmt := []
  /-- The declarations of the variables that hold the constants of the current
  statement that are places (`global_constant`). -/
  places : List Stmt := []
  /-- What surrounds the functions inside others, by their names in `source`. -/
  envs : List (Name × Env) := []
  /-- The variables that each closure refers to, by the name of its struct. -/
  closures : List (Name × List Referred) := []
  /-- The parameters that each callee takes beside the written ones. -/
  passes : List (Name × List Hidden) := []
  /-- Where the variables stand that each closure refers to, in the function
  being read, by the name of the closure's struct. -/
  refs : List (Name × List Place) := []
  /-- The variables that the closures used in the current statement refer to,
  each with the closure, but for those that a call passes. -/
  kept : List (Name × Place) := []
  /-- The declarations that the first pass puts before a function because they
  stand inside it: copies of its statements, closures and plain functions. -/
  headCopies : List Name := []
  made : List Name := []
  /-- The moves of a variable through a reference to it, each with where it is:
  errors that are found after those of the types. -/
  moves : List Rejection := []
  nestedFuns : List Name := []
  /-- The functions inside the functions being read: the one around each, its
  name, the types of its parameters, and whether it is a closure. -/
  nestedTypes : List (Name × Name × List Ty × Bool) := []
  /-- The conformances that are not known: the archetype of a type parameter, or
  a struct of `out`, the trait, the claim that gives it, and the condition. -/
  conforms : List (Name × Name × Claim × Expr) := []
  /-- The methods of structs of `out` that a claim gives, each with it. -/
  waiting : List (Name × Name × Claim) := []
  /-- The methods whose `where` is not true: the struct of `out`, the name, a use's error. -/
  missing : List (Name × Name × CheckError) := []
  /-- The names in `out` of the methods with a `where` that is not false, by
  their structs there and their indices as written. -/
  keptMethods : List ((Name × Nat) × Name) := []
  /-- The structs of `out` that have methods which a condition gives them, as
  the declarations written out. -/
  decls : List (Name × StructDecl) := []
  /-- How many methods each struct declares: its traits give others (`withDefaults`). -/
  declaredMethods : List (Name × Nat) := []
  /-- The fields of literal types, by their structs in `out`: each holds one value. -/
  literals : List ((Name × Name) × Ty) := []
  /-- The errors of conformances, which come after those of all types. -/
  late : List Rejection := []
  /-- The traits that a claim gives to a struct or to the archetype of a type parameter. -/
  widened : List (Name × Name) := []
  /-- Those structs and archetypes as they were before. -/
  before : List (Name × StructDecl) := []
  /-- The claims that hold in the blocks that are marked (`claimsMark`). -/
  regions : List (List Claim) := []
  /-- The claims that hold in the whole of a function or a struct. -/
  whole : List (List Claim) := []
  /-- For each `if` of the program that the first pass has read, by its number
  (`numbered`), whether its condition is known there, and what it is. -/
  decided : List (Nat × Option Bool) := []
  /-- The branches that a `comptime if` does not choose, each with the place of
  its body. -/
  unchosen : List (Name × List Stmt) := []
  /-- The parameters in brackets of the function being read. -/
  own : List Name := []
  /-- The functions that check the constants, by the keys of those. -/
  checkers : List (Name × Name) := []
  /-- The declarations with the code that those and other such functions check. -/
  owners : List (Name × Name) := []
  /-- When those functions have their turns, and which signatures need them. -/
  checks : Checks := {}
  /-- What tells the body being read from others in both passes. -/
  current : String := ""
  /-- The method calls on a value of a type parameter, by their bodies and
  texts, each with the trait whose default values it takes. -/
  viaTrait : List (String × Name) := []
  /-- The calls of a name with several declarations, some with parameters in
  brackets, by their bodies and texts, each with the place of the declaration
  that it runs (`chosenRival`). -/
  chosen : List (String × Nat) := []
  /-- The methods that meet requirements with compile-time code, of several (`noteMet`). -/
  met : List ((Name × Name × Nat) × Nat) := []
  /-- The extensions that give traits (`State.gives`), the numbers of those whose heads were
  checked, the lookups that checked one, each with the turn of its declaration (`bodyTurn`), that turn, and
  the declaration of `source` whose body is being read, with the numbers of the extensions that this does not see,
  and whether a struct is being given its arguments, which looks up nothing. -/
  givers : List Extension := []
  headed : List Nat := []
  early : List (Nat × Nat) := []
  turn : Nat := 0
  place : Name := ""
  unseen : List Nat := []
  applied : Bool := false
  /-- The types of the library that extensions extend. -/
  extended : List Name := []
  /-- The struct whose own condition the method being read, which is one of an extension, does not know. -/
  unproven : Name := ""

/-- Whether the body being read does not see the declaration at `key`. -/
def State.hides (st : State) (key : Name) : Bool := !st.unseen.isEmpty && (st.source.extensionOf key).any st.unseen.contains

/-- The monad of the pass. -/
abbrev M := StateT State (Except Stop)

/-- Rejects the program for `e`, found in the function around `sc`. -/
def reject {α : Type} (sc : Scope) (e : CheckError) : M α := throw (.rejected ⟨sc.within.name, e⟩)

/-- Stops at a construct outside the subset. -/
def outside {α : Type} (what : String) : M α := throw (.outside what)

/-- A name that no program can write, and no other is. -/
def freshName (what : String) : M Name := do
  let n := (← get).fresh
  modify fun s => { s with fresh := n + 1 }
  pure s!"${what}{n}"

/-- An expression that stands for the error `e`: the program is rejected
for it, in its turn among the errors of the program. -/
def erroneous (sc : Scope) (e : CheckError) : M Expr := do
  unless (← get).checking do reject sc e
  let x ← freshName "error"
  modify fun s => { s with marks := (x, e) :: s.marks }
  pure (.call x [])

/-- Notes that the function around `sc` moves the variable at `p` away, which
it only refers to. -/
def addMove (sc : Scope) (p : Place) : M Unit :=
  modify fun s => { s with moves := s.moves ++ [⟨sc.within.name, .transferFromElement p⟩] }

/-- A name that stands for the error `e` where a type or a value stands. -/
def marked (e : CheckError) : M Name := do
  let x ← freshName "error"
  modify fun s => { s with marks := (x, e) :: s.marks }
  pure x

/-- The result of `x`; in the pass that checks every declaration, what `other`
gives for the error when `x` rejects the program. -/
def caught {α : Type} (x : M α) (other : CheckError → M α) : M α := do
  let st ← get
  if !st.checking then x else
  match x.run st with
  | .ok (a, st) => set st; pure a
  | .error (.rejected r) => other r.error
  | .error e => throw e

/-- The rejection `r` of the program that the pass gives, whose marks stand
for their errors, and whose functions that check compile-time code stand for
the declarations with that code. -/
def unmarked (st : State) (r : Rejection) : Rejection :=
  let x := match r.error with
    | .unknownVariable x | .unknownStruct x | .invalidType (.struct x) | .valueAsType x => x
    | _ => ""
  let named (f : Name) : Name := (st.owners.lookup f).getD f
  let error := match r.error with
    | .recursiveStruct f => .recursiveStruct (named f)
    | e => e
  ⟨named r.decl, (st.marks.lookup x <|> st.marks.lookup ("$" ++ x)).getD error⟩

/-- The first mark of an error in the expressions `es`. -/
def markIn? (es : List Expr) : Option Expr :=
  ((Parse.Expr.listCallNames es).find? (·.startsWith "$error")).map (.call · [])

/-- The normal form that the name of a function gives, when it stands for an
unknown value. -/
def State.table (st : State) (f : Name) : Option Norm := st.norms.lookup f

/-- The type of a string literal that is a constant or a parameter in
brackets: a literal stands for it. -/
def staticString : Ty := .struct "StaticString"

/-- Whether `t` is the type of such a literal, by its name or as the type that
the name is bound to (#1820). -/
def isStaticString (t : Ty) : Bool := t == staticString || t == staticText

/-- The expression of the type `t` whose normal form is `n`: a literal when it
is known, and otherwise a call of a function of the program that stands for
the unknown value, always the same for equal values. -/
def symbolFor (n : Norm) (t : Ty) : M Expr := do
  match n, t with
  | .bool b, .bool => return .bool b
  | .int _ p, .num k => if let some n := p.const? then return .num (.ofInt k n)
  | _, _ => pure ()
  let st ← get
  let key := n.key ++ " : " ++ Print.tyText t
  if let some f := st.symbols.lookup key then return .call f []
  let f := s!"value__v{st.symbols.length}"
  let t := if isStaticString t then staticText else t
  let fd : FunDecl := ⟨f, [], t, [.whileLoop (.bool true) [.pass]], none, false⟩
  set { st with
    symbols := (key, f) :: st.symbols, norms := (f, n) :: st.norms
    out := { st.out with funs := st.out.funs ++ [fd] }
    checks := { st.checks with turns := st.checks.turns ++ [(f, Turn.used)] } }
  return .call f []

/-- The normal form of the unknown value of the type `t` that has the name
`x`. -/
def unknownNorm (t : Ty) (x : String) : Norm :=
  match t with
  | .num (.int k) => .atom k x
  | _ => .other x

/-- The type parameter `t` of the declaration `g` with the bounds `bs` as a
type of which only the bounds are known: it is made as `Defaultable` and the
initializers that its traits ask for say. -/
def boundedType (prog : Program) (g t : Name) (bs : List Name) : StructDecl :=
  let sd := Parse.archetype prog g t bs
  let names := boundNames prog (prog.structs.length + 1) bs
  let endless (fd : FunDecl) : FunDecl := { fd with body := [.whileLoop (.bool true) []] }
  -- Of methods that traits ask for alike, one is enough.
  let shape (m : FunDecl × Bool) := (m.1.name, m.2, m.1.params.map (·.ty))
  let asked := (conformedTraits prog sd).flatMap fun tr => tr.withStatics.map fun m =>
    (Parse.FunDecl.renameStruct tr.name sd.name m.1, m.2)
  let more := asked.foldl (init := sd.withStatics) fun ms m => if ms.any (shape · == shape m) then ms else ms ++ [m]
  let (inits, methods) := more.partition (·.1.name == "__init__")
  let inits := inits.map (endless ·.1) ++ if !names.contains "Defaultable" then [] else
    [endless ⟨"__init__", [⟨.out, "self", .struct sd.name⟩], .noneType, [], none, false⟩]
  { sd with
    copying := if names.contains "TrivialRegisterPassable" then .implicit else sd.copying
    registerPassable := names.contains "TrivialRegisterPassable"
    methods := methods.map (endless ·.1), statics := staticNames methods, required := []
    replacedInits := inits.dropLast, init := inits.getLast? }

/-- Adds a statement that checks what stands before the current one. -/
def addExtra (s : Stmt) : M Unit := modify fun st => { st with extra := st.extra ++ [s] }

/-- The statements added since the last call of this. -/
def takeExtra : M (List Stmt) := modifyGet fun st => (st.extra, { st with extra := [] })

/-- The body of a function that is not read yet: it never ends, so that it
misses no `return`. No loop that a program writes has an empty body, which
tells it from them (`MojoGrimoire.Check.endsUnread`). -/
def stubBody : List Stmt := [.whileLoop (.bool true) []]

end MojoGrimoire.Comptime
