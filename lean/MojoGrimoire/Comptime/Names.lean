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

/-- Finds what `m` is: a constant is computed, once, from its own scope. A
constant that needs its own value is `recursiveStruct`, and so is one with
parameters that needs itself with other arguments (`forceOf`). -/
def force (r : Reader) (sc : Scope) (m : Meaning) : M Meaning := do
  let .later key t e names within wrap := m | pure m
  let st ← get
  if let some m := st.computed.lookup key then return m
  if st.open_.contains key then reject sc (.recursiveStruct key)
  modify fun st => { st with open_ := key :: st.open_ }
  let sc : Scope := { names, within, wrap, static := true, finding := sc.finding }
  let t ← if t == .unknown then pure t else r.ty sc t
  let m ← r.meaning sc t e
  modify fun st => { st with open_ := st.open_.erase key, computed := (key, m) :: st.computed }
  pure m

/-- What `m` is, the constant that the declaration `c` gives: `force`, where
no constant names its own declaration, whatever its arguments. A function that
it calls may, as its body is read by itself. -/
def forceOf (r : Reader) (sc : Scope) (c : Name) (m : Meaning) : M Meaning := do
  unless m matches .later .. do return m
  if sc.finding.contains c then reject sc (.recursiveStruct c)
  force r { sc with finding := c :: sc.finding } m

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

/-- The markers of the methods of the traits of the program `p`. -/
def traitMethodMarkers (p : Program) : List (Name × Markers) :=
  p.markers.filter fun (key, _) => p.structs.any fun sd => sd.trait && key.startsWith (sd.name ++ ".")

/-- The error of a value that no constant may use. -/
def dynamicError (x : Name) : CheckError := .valueAsType x

/-- Whether the program `source` declares a struct or a function named `x`: one
that its declarations only name, such as `B[X]` for the `X` of another, has no
body of its own to check. -/
def declares (source : Program) (x : Name) : Bool :=
  let written := (x.splitOn "__of").headD x
  source.structs.any (·.name == written) || source.funs.any (·.name == written)

end MojoGrimoire.Comptime
