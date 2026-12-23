import MojoGrimoire.Comptime.Arguments

/-!
Calls of declarations with parameters in brackets, and of closures.

Each reading of a call, one for each declaration of the name, is tried in
turn. The arguments in brackets that are left open come from the types of the
arguments of the call.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The callee that makes a value of the type `t`, with its arguments. -/
def construct (t : Ty) (args : List Expr) : Expr :=
  match t with
  | .struct s => .call s args
  | .list u => if args.isEmpty then .list t [] else .listInit u args
  | .bool => .call "Bool" args
  | .string => .call "String" args
  | .num .bool => .call NumTy.bool.name args
  | .num k => .call k.name args
  | t => if args.any fun e => (splitKeyword e).1.isSome then .call (Print.tyText t) args else .list t args

/-- The initializers of the struct `s` as written, by their names in
`Program.defaults` with their parameters: its fields for the one that
`@fieldwise_init` gives. -/
def initParams (sd : StructDecl) : List (Name × List Param) :=
  let inits := (sd.earlierInits ++ sd.init.toList).zipIdx
  (if sd.fieldwiseInit then [("", sd.fields.map fun (f, t) => ⟨.read, f, t⟩)] else []) ++
    inits.map fun (fd, i) => (overloadName (sd.name ++ ".__init__") i, fd.params)

/-- Tries each of the readings `xs` in order, and gives the first that is not
rejected, or the error of the last. -/
def firstOf {α β : Type} (other : M β) (f : α → M β) : List α → M β
  | [] => other
  | [a] => f a
  | a :: as => do
    let st ← get
    match (f a).run st with
    | .ok (b, st) => set st; pure b
    | .error (.rejected _) => firstOf other f as
    | .error e => throw e

/-- Creates a value of the struct `s`, which has parameters, with the
arguments `args`: those that the brackets `brackets` leave open come from the
arguments of the call. -/
def constructOpen (r : Reader) (sc : Scope) (s : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let sig := (signature? (← get).source s).getD {}
  let source := (← get).source
  let one (init : Name × List Param) : M Expr := do
    let .ok given := filledBy source init.1 init.2 args | reject sc (.noMatchingInit (.struct s))
    let params ← bindParams r sc s sig [] brackets (inferFrom sc given) (some (.noMatchingInit (.struct s)))
    let x ← requestStruct r s params
    pure (.call x (args ++ (← hiddenArgs (x ++ ".__init__"))))
  firstOf (reject sc (.noMatchingInit (.struct s))) one (initParams sd)

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  pure (all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {}))

/-- Whether the text `s` of a type names the parameter `x`. -/
def Name.mentions (x s : Name) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).contains x

/-- Calls the function `g` of the program, one of whose declarations has
parameters, with `brackets` in brackets. -/
def callOpen (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let source := (← get).source
  let filled (i : Nat) (fd : FunDecl) :=
    filledBy source (overloadName g ((source.funs.take i).countP (·.name == g))) fd.params args
  let one (c : Nat × FunDecl × CtSig) : M Expr := do
    let (i, fd, sig) := c
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit g fd.params.length args.length why)
    let params ← bindParams r sc g sig [] brackets (inferFrom sc given)
    let x ← requestFun r i params
    pure (.call x (args ++ (← hiddenArgs x)))
  let st ← get
  let fits := (← candidates g).filter fun c => ((one c).run st) matches .ok _
  let types (c : Nat × FunDecl × CtSig) := (c.2.1.params.map (·.ty), c.2.2.params.map (·.kind))
  if let c :: cs := fits then
    if args.isEmpty && cs.any (types · == types c) then return ← erroneous sc (.ambiguousCall g)
  let call := firstOf (reject sc (.unknownVariable g)) one (← candidates g)
  let [(i, fd, sig)] ← candidates g | call
  caught call fun e => do
    -- An argument that does not fit comes before a parameter without a value
    -- and before a claim that does not hold.
    let ps := (fd.params.filter (·.conv != .out)).map (·.ty)
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => Name.mentions p.name x
    if brackets.length ≤ sig.params.length && e matches .arityMismatch .. | .violatedConstraint .. | .unprovenConstraint _ | .unexpectedKeyword _ then
      if let .ok filled := filled i fd then
        for (t, a) in filled do
          if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with static := true } t) (some a))
          modify fun st => { st with fresh := st.fresh + 1 }
        let given := brackets.length
        if e matches .arityMismatch .. && given < sig.params.length && ps.any open_ then
          return ← erroneous sc (.typeMismatch (.struct g) .unknown)
    erroneous sc e

/-- The method `m` of the struct `x` of the program that has parameters of its
own, called with `args` and `brackets` in brackets, by its name there; `m`
itself when it has none. -/
def methodOpen (r : Reader) (sc : Scope) (x m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Name := do
  let some (s, _) := (← get).structs.lookup x | pure m
  let some sd ← sourceStruct? s | pure m
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := (← envOf s).names ++ [("Self", Meaning.type (.struct x))]
  let one (c : Nat × FunDecl × CtSig) : M Name := do
    let (i, fd, sig) := c
    let ps := if sd.statics.contains m then fd.params else fd.params.drop 1
    let key := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
    -- The receiver of `S.m(…)` is an argument like any other.
    let given ← match filledBy p key ps args with
      | .ok given => pure given
      | .error why => match filledBy p key fd.params args with
        | .ok given => pure given
        | .error _ => reject sc (misfit m ps.length args.length why)
    requestMethod r x i (← bindParams r sc m sig names brackets (inferFrom sc given))
  firstOf (pure m) one all

/-- Whether the value at the place `p` is a closure with parameters in
brackets. -/
def isOpenClosure (sc : Scope) (p : Place) : M Bool := do
  if (← get).closures.isEmpty then return false
  match ← typeOf sc (.place p) with
  | some (.struct s) => pure (signature? (← get).source (s ++ ".__call__")).isSome
  | _ => pure false

/-- Calls the value at the place `p`, a closure or one of a function type, with
`brackets` in brackets. A closure takes the variables that it refers to
too. -/
def callValueAt (r : Reader) (sc : Scope) (p : Place) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let args ← ownArgs sc (typeOf sc (.place p)) (← args.mapM (r.expr sc))
  if ← isOpenClosure sc p then
    if let some (.struct s) ← typeOf sc (.place p) then
      let m ← methodOpen r sc s "__call__" brackets (args ++ (← hiddenArgs (s ++ ".__call__")))
      return .method p m (args ++ (← hiddenArgs (s ++ "." ++ m)))
  let more ← valueArgs sc p
  let named := args.any fun e => (splitKeyword e).1.isSome
  if named then if let some (.struct _) ← typeOf sc (.place p) then
    return .method p "__call__" (args ++ more)
  match p with
  | .var f => pure (.call f (args ++ more))
  | p => pure (if more.isEmpty then .callValue .unknown (.place p) args else .method p "__call__" (args ++ more))

end MojoGrimoire.Comptime
