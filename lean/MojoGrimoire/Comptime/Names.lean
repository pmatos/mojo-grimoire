import MojoGrimoire.Comptime.Bind
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Check.TraitDecls

/-!
What a name stands for: a variable of the running program, a constant, a
parameter, a type, a function, or a declaration that still needs arguments
in brackets.

A constant is computed when it is used, once. A name inside a struct that
belongs to the struct is `Self.k`; the constants and parameters of the type
of a value `p` are also `p.k` (`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The parts of the pass that read an expression, a place, a type and a
block of statements, each in its scope, as what stands for it in the
program, and what an expression or a place is at compile time. Each module of
the pass gives one step of one part from the others. -/
structure Reader where
  expr : Scope → Expr → M Expr
  place : Scope → Place → M Place
  ty : Scope → Ty → M Ty
  /-- What an expression of compile-time code is, where a type is expected. -/
  meaning : Scope → Ty → Expr → M Meaning
  /-- What a place is, if that is known at compile time. -/
  known : Scope → Place → M (Option Meaning)
  block : Scope → List Stmt → M (List Stmt)

/-- The struct or trait `s` of the program as written. -/
def sourceStruct? (s : Name) : M (Option StructDecl) := do
  pure ((← get).source.structs.find? (·.name == s))

/-- What the constant `c` with no parameters stands for, for each of its
names, where the names `names` are in scope and `prefix` tells its keys from
those of other declarations. -/
def constMeanings (keys : Name) (names : List (Name × Meaning)) (within : FunDecl)
    (wrap : List Stmt → List Stmt) (x : Name) (t : Ty) (e : Expr) : List (Name × Meaning) :=
  match x.splitOn ", " with
  | [x] => [(x, .later (keys ++ x) t e names within wrap)]
  | xs => xs.zipIdx.map fun (x, i) =>
    let part : Expr := match e with
      | .call "$tuple" es => es.getD i (.call tupleCall [])
      | e => .place (.index (.deref "$ref0" e) (.int i))
    (x, .later (keys ++ x) .unknown part names within wrap)

/-- The function that a constant of the file or of the struct `owner` stands
in, where nothing else is. -/
def declScope (owner : Name) : FunDecl := ⟨owner, [], .noneType, [], none, false⟩

/-- What the constant `x` of the declaration `owner`, or of the file, is,
where `names` are in scope and `keys` tells its instance. -/
def constantOf (owner : Option Name) (keys : Name) (names : List (Name × Meaning)) (x : Name) :
    M (Option Meaning) := do
  let cs := (← get).source.constants.filter fun c => c.owner == owner && (c.name.splitOn ", ").contains x
  match cs.head? with
  | none => pure none
  | some c =>
    if !c.sig.params.isEmpty then pure (some (.family (owner.elim x (· ++ "." ++ x)))) else
    let some e := c.value | pure none
    pure ((constMeanings keys names (declScope (owner.getD x)) id c.name c.ty e).lookup x)

/-- Whether the type `t` of a constant names no trait: such a constant is a
value, and one of a trait a type. -/
def isPlainType (source : Program) (t : Ty) : Bool :=
  (Ty.structNames t).all fun s =>
    !(preludeTraits.contains s || source.structs.any fun sd => sd.trait && sd.name == s) && (nameParts s).isNone

/-- Whether `t` is the type of a number, a truth value or a text. -/
def isBasic (t : Ty) : Bool := t matches .num _ | .bool | .string

/-- The value of the constant `m`, which is computed once, from its own scope. A
constant that needs its own value is `recursiveStruct`. A value of another type
than the declared one has its own errors first. -/
def compute (r : Reader) (sc : Scope) (m : Meaning) : M Meaning := do
  let .later key t e names within wrap := m | pure m
  let st ← get
  if let some m := st.computed.lookup key then return m
  if st.open_.contains key then reject sc (.recursiveStruct key)
  modify fun st => { st with open_ := key :: st.open_ }
  let sc : Scope := { names, within, wrap, static := true }
  let isValue := t != .unknown && isPlainType st.source t
  let t ← if t == .unknown then pure t else r.ty sc t
  let read := do
    let m ← r.meaning sc t e
    if isValue && m matches .type _ | .traits _ then reject sc (.typeMismatch t .unknown)
    -- An unknown value, such as a parameter in brackets, converts to no other type.
    if let .value (.call f []) u := m then
      if ((← get).table f).isSome && u != t && isBasic u && isBasic t then reject sc (.typeMismatch t u)
    pure m
  let m ← caught read fun err => do
    let _ ← r.meaning sc .unknown e
    let mark := Expr.call (← marked err) []
    addExtra (.expr mark)
    pure (.value mark .unknown)
  modify fun st => { st with open_ := st.open_.erase key, computed := (key, m) :: st.computed }
  pure m

/-- Declares the function that checks the constant `m`, if there is none yet,
and gives its name. A type that names a struct of the program is checked as
that of a variable. -/
def checkerOf (r : Reader) (sc : Scope) (m : Meaning) : M Name := do
  let .later key _ _ _ within _ := m | pure ""
  if let some f := (← get).checkers.lookup key then return f
  let around ← takeExtra
  let (f, i) ← declareCheck within.name .used []
  modify fun st => { st with checkers := (key, f) :: st.checkers }
  let wrong ← caught (do
      match ← compute r sc m with
      | .type t => if !(Ty.structNames t).isEmpty then addExtra (.decl "check__type" t none)
      | .value e .unknown => if ← isCheck e then addExtra (.expr e)
      | _ => pure ()
      pure []) fun e => do pure [Stmt.expr (.call (← marked e) [])]
  let checks ← takeExtra
  modify fun st => { st with
    extra := around
    out := setBody st.out (.func i) (if (checks ++ wrong).isEmpty then [.pass] else checks ++ wrong) }
  pure f

/-- Finds what `m` is. In the pass that checks every declaration, a use of a
constant calls the function that checks it. Where a wrong constant is used,
that call stands for its value, so that its error has the place of the use
among the errors of the statement. -/
def force (r : Reader) (sc : Scope) (m : Meaning) : M Meaning := do
  let .later key .. := m | pure m
  unless (← get).checking do return ← compute r sc m
  let check := Expr.call (← checkerOf r sc m) []
  let inside := (← get).open_.contains key
  let v ← caught (some <$> compute r sc m) fun e => do
    -- The check meets the cycle itself, after what it needs before.
    if inside then
      addExtra (.expr check)
      addExtra (.expr (.call (← marked e) []))
    pure none
  let wrong ← match v with
    | some (.value e .unknown) => isCheck e
    | v => pure v.isNone
  if wrong then return .value check .unknown
  addExtra (.expr check)
  pure (v.getD m)

/-- The mark of the error `e` of a use of the constant that is `v`, whose own
errors come before it. -/
def markedUse (sc : Scope) (v : Expr) (e : CheckError) : M Name := do
  unless (← get).checking do reject sc e
  if ← isCheck v then addExtra (.expr v)
  marked e

/-- What the constant `k` that a trait promises of the type parameter whose
archetype is `a` is: an unknown value, or a type of which the bounds are
known. -/
def promised (a : StructDecl) (k : Name) : M (Option Meaning) := do
  let st ← get
  let traits := (if a.trait then [a] else []) ++ conformedTraits st.source a
  let cs := st.source.constants.filter fun c => c.name == k && traits.any fun tr => some tr.name == c.owner
  let some c := cs.head? | pure none
  let key := s!"{a.name}.{k}"
  match c.ty with
  | .struct tr =>
    if !(preludeTraits.contains tr || st.source.structs.any fun sd => sd.trait && sd.name == tr) then
      return some (.value (← symbolFor (.other key) c.ty) c.ty)
    let b := archetypeName a.name k
    unless st.out.structs.any (·.name == b) do
      set { st with out := { st.out with structs := st.out.structs ++ [boundedType st.out a.name k [tr]] } }
    return some (.type (.struct b))
  | t => return some (.value (← symbolFor (unknownNorm t key) t) t)

/-- What the member `k` of the type `t` is, if it is known at compile time: a
parameter or a constant of its struct, or a constant that a trait gives it.
-/
def memberOf (t : Ty) (k : Name) : M (Option Meaning) := do
  let .struct i := t | pure none
  let some (s, params) := (← get).structs.lookup i
    | match findStruct (← get).out i with
      | some sd => if sd.archetype || sd.trait then promised sd k else pure none
      | none => pure none
  if let some m := params.lookup k then return some m
  let names := [("Self", Meaning.type t)]
  let keys := i ++ "."
  if let some m ← constantOf (some s) keys names k then return some m
  let some sd ← sourceStruct? s | pure none
  for tr in conformedTraits (← get).source sd do
    if let some m ← constantOf (some tr.name) keys names k then return some m
  pure none

/-- Whether some struct or trait of the program has a parameter or a constant
named `k`. -/
def isMemberName (k : Name) : M Bool := do
  let p := (← get).source
  pure <| p.constants.any (fun c => c.owner.isSome && (c.name.splitOn ", ").contains k) ||
    p.signatures.any fun (s, sig) => p.structs.any (·.name == s) && sig.params.any (·.name == k)

/-- The first name in the type `t` that nothing declares. -/
def unknownIn (st : State) (t : Ty) : Option Name :=
  (Ty.structNames t).find? fun s =>
    s.all (fun c => c.isAlphanum || c == '_') && !st.source.structs.any (·.name == s) &&
      nameError st.out true s matches some (.unknownVariable _)

/-- Rejects the expression `e`, which stands where a type is expected and is
none: a name that nothing declares is unknown. -/
def notType {α : Type} (sc : Scope) (e : Expr) : M α := do
  if let .place (.var x) := e then
    if (sc.names.lookup x).isNone then
      if let some x := unknownIn (← get) (.struct x) then reject sc (.unknownVariable x)
  reject sc (.typeMismatch (.struct "AnyType") .int)

/-- The type that the expression `e` of the program has where it stands. -/
def typeOf (sc : Scope) (e : Expr) : M (Option Ty) := do
  return (← typeWhere (← get).out sc.within sc.wrap .unknown e).map (·.1)

/-- The type that the name `x` of the prelude names, if it names one. -/
def preludeType? (x : Name) : Option Ty :=
  if x == "NoneType" then some .noneType else
  match namedType x, NumTy.ofPrelude? x with
  | .struct _, some t => some (.num t)
  | .struct _, none => if preludeTypes.contains x then some (.struct x) else none
  | t, _ => some t

/-- The signature in brackets of the declaration `key` of the program, its
plain type parameters included. -/
def signature? (p : Program) (key : Name) : Option CtSig :=
  p.signatures.lookup key <|>
    (p.generics.lookup key).map fun tps => { params := tps.map fun (t, bs) => { name := t, bounds := bs } }

/-- The error of a value that no constant may use. -/
def dynamicError (x : Name) : CheckError := .valueAsType x

/-- Whether a value of the type `t` is made from a constant wherever the
constant is used. -/
def madeImplicitly (prog : Program) : Ty → Bool
  | .list _ | .array .. | .listIter .. => false
  | .struct s => match findStruct prog s with
    | some sd => sd.copying == .implicit
    | none => match writtenTy (.struct s) with
      | .fn ps _ _ => ps.toList.all fun (_, _, t) => !(t matches .list _ | .array ..)
      | _ => true
  | .fn ps r _ => (appliedGeneric? r).isNone || ps.toList.all fun (_, _, t) => match t with
    | .list _ | .array .. => false
    | .struct s => (findStruct prog s).all (·.copying == .implicit)
    | _ => true
  | _ => true

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. A
constant that holds a type or a trait stands for its name. -/
def use (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  let named (n : Name) : M Expr :=
    if sc.static then erroneous sc (.valueAsType x) else pure (.call (typeValueName n) [])
  match m with
  | .value e t =>
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type t => named (Print.tyText t)
  | .traits _ => named x
  | .family g => erroneous sc (.arityMismatch g 0 0)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))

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

/-- The call with the arguments `args` of `m`, named `x`: a type creates a
value, and a function is called. Any other value is called as one of the
running program is, so that a type with no `__call__` is an error after those
of the arguments. -/
def callOf (sc : Scope) (x : Name) (m : Meaning) (args : List Expr) : M Expr := do
  let prog := (← get).out
  match m with
  | .type t => pure (construct t args)
  | .value (.place (.var g)) _ => pure (.call g args)
  | .value e t =>
    let callable : Bool := match t with
      | .struct s => (findStruct prog s).any (·.methods.any (·.name == "__call__"))
      | _ => false
    pure (.callValue .unknown (← if callable then use sc x m else pure e) args)
  | m => use sc x m

end MojoGrimoire.Comptime
