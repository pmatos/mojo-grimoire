import MojoGrimoire.Comptime.AppliedLibrary
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Comptime.MemberValues

/-!
The calls that create a value of a struct of the program.

An initializer with parameters in brackets of its own competes with the other
initializers as a function with them does with others of its name
(`MojoGrimoire.Comptime.chosenRival`), and with the one that `@fieldwise_init`
gives. Whatever makes it unfit, such as a bound that a type does not meet, a
claim that does not hold or a parameter that nothing tells, leaves the call
without an initializer (`tests/sweep/variadic-overloads/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Creates a value of the struct `x` of the program with the arguments `args`,
and `brackets` in brackets after the name of the initializer: `S.__init__[Int](3)`.
`call` is the text of the call. -/
def initOpen (r : Reader) (sc : Scope) (x call : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  -- The type of the value names the origins that the call gives (#1822).
  let whole := x
  let x := heldStruct x
  let some (s, _) := (← get).structs.lookup x | return .call x args
  let some sd ← sourceStruct? s | return .call x args
  let typed (e : Expr) : Expr := if whole == x then e else .list (.struct whole) [e]
  let source := (← get).source
  let inits := initSignatures source sd
  let made (args : List Expr) : M Expr := do pure (typed <| .call x (args ++ (← hiddenArgs (x ++ ".__init__"))))
  if inits.all (·.2 == {}) then return ← made args
  let names := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let written := inits.zipIdx.map fun ((fd, sig), i) =>
    ({ index := i, key := overloadName (s ++ ".__init__") i, params := (withSelf s fd).params.tail, sig, skipped := 1
       implicit := sd.implicitInits.contains i } : Rival)
  let out := (← get).out
  let fields := (((findStruct out x).map (·.fields)).getD []).map (·.2)
  let fieldwise : Rival :=
    { index := inits.length, key := "", sig := {}
      params := (sd.fields.zip fields).map fun ((f, t), u) => ⟨if byValueIn out u then .read else .owned, f, t⟩ }
  let bind (c : Rival) : M (List (Name × Meaning)) := do
    let all := ((inits[c.index]?).map (·.1.params)).getD c.params
    let .ok given := filledBy source c.key all args | reject sc (.noMatchingInit (.struct x))
    bindParams r sc s c.sig names brackets fun f => inferFrom r sc { names, within := declScope s } given f >>= inferDefaults r c.key all names args
  -- One with parameters in brackets does not keep `Defaultable` from giving its own.
  let derived : List Rival := if !args.isEmpty || !derivesInit source (withPlainInits source sd).1 then [] else
    [{ index := inits.length + 1, key := "", sig := {}, params := [] }]
  match ← chosenRival r sc x call (written ++ (if sd.fieldwiseInit then [fieldwise] else []) ++ derived) names args bind with
  | .error f =>
    -- `S(copy=x)` copies when no initializer has a parameter of this name.
    let copies := args matches [.call "$keyword copy" _] | [.call "$keyword move" _]
    pure (if copies && isNoMatchName f then typed (.call x args) else .call f args)
  | .ok c =>
    if c.sig == {} then made args else do
      let tag ← requestInit r x c.index (← bind c)
      pure (typed <| taggedCall x tag (args ++ (← hiddenArgs (x ++ "." ++ tag))))

/-- Creates a value of the type `t` with the arguments `args`. `call` is the text
of the call. A literal type has one value (`madeLiteral`). -/
def constructed (r : Reader) (sc : Scope) (t : Ty) (call : Name) (args : List Expr) : M Expr :=
  if isLiteralType t then madeLiteral sc t args else
  match t with
  | .struct x => initOpen r sc x call [] args
  | t => pure (construct t args)

/-- The copy of the place `p` where nothing runs, when it is of a type of the library that cannot
be copied: a new value also of a list of such elements (`Scope.neverHolds`). -/
def neverCopied? (sc : Scope) (p : Place) : M (Option Expr) := do
  unless sc.neverHolds do return none
  let some t ← typeOf sc (.place p) | return none
  unless unmetByLibrary (← get) t "Copyable" do return none
  let f ← freshName "never"
  modify fun st => { st with out := { st.out with funs := st.out.funs ++ [{ name := f, params := [], result := t, body := stubBody }] } }
  return some (.call f [])

/-- The value that the member `m` of the library type `p` with its arguments makes
of `args`, when it is a type: `List[Int].T(4)` (#1224). -/
def memberMade? (r : Reader) (sc : Scope) (p : Place) (m call : Name) (args : List Expr) : M (Option Expr) := do
  let some x := appliedMember? p m | return none
  let some (.type t) ← r.known sc (.var x) | return none
  constructed r sc t call args

/-- The scope of the declarations in the struct `s`, whose parameters have no
values. -/
def structScope (s : Name) : Scope := { names := [("Self", .family s [] [])], within := declScope s }

/-- The call with the arguments `args` of `m`, named `x`, whose text is `call`: a
type creates a value (`constructed`), and a function is called with the variables
that the closures among its arguments refer to (`hiddenArgs`). Any other value is called as one of the
running program is, so that a type with no `__call__` is an error after those
of the arguments. -/
def callOf (r : Reader) (sc : Scope) (x call : Name) (m : Meaning) (args : List Expr) : M Expr := do
  let prog := (← get).out
  match m with
  | .type t => constructed r sc t call args
  | .value (.place (.var g)) _ => do pure (.call g (args ++ (← hiddenArgs g)))
  | .value e t =>
    let callable : Bool := match t with
      | .struct s => isStaticType s || (findStruct prog s).any (·.methods.any (·.name == "__call__"))
      | _ => false
    pure (.callValue .unknown (← if callable then use r sc x m else pure e) args)
  | m => use r sc x m

/-- The initializers of the struct `s` as written, by their names in
`Program.defaults` with their parameters: its fields for the one that
`@fieldwise_init` gives. -/
def initParams (sd : StructDecl) : List (Name × List Param) :=
  let inits := (sd.earlierInits ++ sd.init.toList).zipIdx
  (if sd.fieldwiseInit then [("", sd.fields.map fun (f, t) => ⟨.read, f, t⟩)] else []) ++
    inits.map fun (fd, i) => (overloadName (sd.name ++ ".__init__") i, fd.params)

/-- The initializers of the struct `sd` that no `initParams` has and the call with the
arguments `args` may run, with their parameters: the one that `Defaultable` gives it,
and those that copy and move, written or not. They come with the instance, which
has them where the condition of the trait holds. -/
def givenInits (p : Program) (sd : StructDecl) (args : List Expr) : List (Name × List Param) :=
  match args with
  | [] =>
    if derivesInit p sd || (conditionsOf p sd).any (·.1 == "Defaultable") then [("", [])] else []
  | [.call "$keyword copy" _] => [("", [⟨.read, "copy", .struct "Self"⟩])]
  | [.call "$keyword move" _] => [("", [⟨.owned, "move", .struct "Self"⟩])]
  | _ => []

/-- Creates a value of the struct `s`, which has parameters, with the
arguments `args`: those that `start` and the brackets `brackets` leave open come from
the arguments of the call. `call` is the text of the call. -/
def constructOpen (r : Reader) (sc : Scope) (s : Name) (start : Start) (call : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let sig := (signature? (← get).source s).getD {}
  let source := (← get).source
  let one (init : Name × List Param) : M Expr := do
    let .ok given := filledBy source init.1 init.2 args | reject sc (.noMatchingInit (.struct s))
    let given := given.map fun (t, a) => (heldMembers source sd 100 t, a)
    let params ← bindParams r sc s sig [] brackets (fun f => inferFrom r sc (structScope s) given f >>= inferDefaults r init.1 init.2 [] args)
      (some (.noMatchingInit (.struct s))) start
    initOpen r sc (← reachStruct r sc s params) call [] args
  let made := firstOf (reject sc (.noMatchingInit (.struct s))) one (initParams sd ++ givenInits source sd args)
  -- Without brackets, a `where` that does not hold leaves no initializer.
  if !brackets.isEmpty then return ← made
  caught made fun e => reject sc (if e matches .violatedConstraint .. then .noMatchingInit (.struct s) else e)

end MojoGrimoire.Comptime
