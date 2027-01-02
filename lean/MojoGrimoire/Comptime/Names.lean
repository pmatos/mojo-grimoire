import MojoGrimoire.Comptime.Origins
import MojoGrimoire.Comptime.Promises
import MojoGrimoire.Comptime.Slots
import MojoGrimoire.Comptime.Turns
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Core.StaticMethods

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
  /-- The error of an expression by itself. -/
  wrong : Scope → Expr → M (Option CheckError) := fun _ _ => pure none
  /-- The error of a function type with parameters in brackets, once. -/
  typeError : Name → M (Option CheckError) := fun _ => pure none
  /-- Reads the signatures that the type of an expression needs, if they wait for that. -/
  needed : Expr → M Unit := fun _ => pure ()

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
    (x, .later (keys ++ x) .unknown (.place (.index (.deref "$refMember" e) (.int i))) names within wrap)

/-- The function that a constant of the file or of the struct `owner` stands
in, where nothing else is. -/
def declScope (owner : Name) : FunDecl := ⟨owner, [], .noneType, [], none, false⟩

/-- Whether `names`, which declares one constant or several (`a, b`), declares
`x`. -/
def declaresName (names x : Name) : Bool :=
  names == x || names.contains ',' && (names.splitOn ", ").contains x

/-- What the constant `x` of the declaration `owner`, or of the file, is,
where `names` are in scope and `keys` tells its instance. -/
def constantOf (owner : Option Name) (keys : Name) (names : List (Name × Meaning)) (x : Name) :
    M (Option Meaning) := do
  let cs := (← get).source.constants.filter fun c => c.owner == owner && declaresName c.name x
  match cs.head? with
  | none => pure none
  | some c =>
    if c.sig != {} then pure (some (.family (owner.elim x (· ++ "." ++ x)) (if owner.isSome then names else []) [])) else
    let some e := c.value | pure none
    -- The traits that bound a type are no type of a value.
    let ty := if (memberBounds (← get).source c).isSome then .unknown else c.ty
    pure ((constMeanings keys names (declScope (owner.getD x)) id c.name ty e).lookup x)

/-- Whether the type `t` of a constant names no trait: such a constant is a
value, and one of a trait a type. -/
def isPlainType (source : Program) (t : Ty) : Bool :=
  (Ty.structNames t).all fun s =>
    !(preludeTraits.contains s || source.structs.any fun sd => sd.trait && sd.name == s) && (nameParts s).isNone

/-- Whether `t` is the type of a number, a truth value or a text. -/
def isBasic (t : Ty) : Bool := t matches .num _ | .bool | .string

/-- What the value `e` of a constant is, whose type was written as `t` and is
`t'`, if it has one. -/
def declaredMeaning (r : Reader) (sc : Scope) (t t' : Ty) (e : Expr) : M Meaning := do
  let st ← get
  let m ← r.meaning sc t' e
  if t != .unknown && isPlainType st.source t && m matches .type _ | .traits _ then reject sc (.typeMismatch t' .unknown)
  -- An unknown value, such as a parameter in brackets, converts to no other type.
  if let .value (.call f []) u := m then
    if ((← get).table f).isSome && u != t' && isBasic u && isBasic t' then reject sc (.typeMismatch t' u)
  pure m

/-- The extensions that the declaration `key` does not see. In a copy of one that has parameters, a value of these has
what an extension with a trait gives its type. -/
def State.hiddenFrom (st : State) (key : Name) (isOpen : Bool := false) : List Nat :=
  let source := st.source
  let isOpen := isOpen || [key, (key.splitOn ".").headD ""].any fun k => (signature? source k).any (·.params != [])
  (source.extensions.filter fun e => !source.sees key e && (st.checking || !isOpen || e.traits.isEmpty)).map (·.number)

/-- What tells that the declarations `keys`, which stand in the body being read, see the extensions that it does. -/
def State.nestedSight (st : State) (keys : List Name) : List (Name × List Decorator) :=
  if st.source.mark.isEmpty then [] else
  let place (e : Extension) := (st.source.sightOf st.place e).getD 0
  let seen := (st.source.extensions.filter (!st.unseen.contains ·.number)).mergeSort (place · ≤ place ·)
  if seen.isEmpty then [] else keys.map (·, [seesExtensions (seen.map (·.number))])

/-- Reads by `act` what stands in the head of the declaration `key`, or in its value, which sees what its file does,
and so does the check of what it needs. -/
def seeing {α : Type} (key : Name) (act : M α) : M α := do
  let st ← get
  if st.source.mark.isEmpty || !st.source.decorators.any fun (_, ds) => ds.any (·.name == extendsDecorator) then act else
  let unseen := st.hiddenFrom key
  set { st with place := key, unseen, extra := [] }
  let a ← act
  let mut added ← takeExtra
  if !added.isEmpty && unseen != st.unseen then
    let (f, _) ← declareCheck ((key.splitOn ".").headD key) .used added
    added := [.expr (.call f [])]
  modify fun st' => { st' with place := st.place, unseen := st.unseen, extra := st.extra ++ added }
  pure a

/-- The declaration whose file the constant `key` of `owner` stands in, or `none` for one of a body. -/
def State.constantPlace (st : State) (key owner : Name) : Option Name :=
  let x := ((key.splitOn ".").getLast?).getD key
  if st.source.constants.any fun c => c.owner.isNone && declaresName c.name owner then some owner else
  if !st.source.structs.any (·.name == owner) then none else
  ((st.source.constantExtension? owner x).map (·.head)).getD owner

/-- The value of the constant `m`, which is computed once, from its own scope. A
constant that needs its own value is `recursiveStruct`, and so is one with
parameters that needs itself with other arguments (`forceOf`). A value of
another type than the declared one has its own errors first. -/
def compute (r : Reader) (sc : Scope) (m : Meaning) : M Meaning := do
  let .later key t e names within wrap := m | pure m
  let st ← get
  if let some m := st.computed.lookup key then return m
  if st.open_.contains key then reject sc (.recursiveStruct key)
  modify fun st => { st with open_ := key :: st.open_ }
  let sc : Scope := { names, within, wrap, static := true, finding := sc.finding }
  let read : M Meaning := do
    let t' ← if t == .unknown then pure t else r.ty sc t
    caught (declaredMeaning r sc t t' e) fun err => do
      let _ ← r.meaning sc .unknown e
      let error := Expr.call (← marked err) []
      addExtra (.expr error)
      pure (.value error .unknown)
  let m ← (st.constantPlace key within.name).elim read (seeing · read)
  modify fun st => { st with open_ := st.open_.erase key, computed := (key, m) :: st.computed }
  pure m

/-- The first name in the type `t` that nothing declares. -/
def unknownIn (st : State) (t : Ty) : Option Name :=
  (Ty.structNames t).find? fun s =>
    s != "_" && s.all (fun c => c.isAlphanum || c == '_') && !st.source.structs.any (·.name == s) &&
      nameError st.out true s matches some (.unknownVariable _)

/-- The error of the function type `k`, which is a trait and the value of a constant in the scope `sc`:
that of what it says, or a name in it that nothing declares. -/
def traitError? (r : Reader) (sc : Scope) (k : Name) : M (Option CheckError) := do
  if isOpenFunction k then
    let .struct k := ← r.ty sc (.struct k) | return none
    return ((← get).marks.lookup k).or (← r.typeError k)
  let some t := traitType? k | return none
  let st ← get
  pure ((Ty.structNames t).findSome? fun x =>
    if (sc.names.lookup x).isSome then none else (unknownIn st (.struct x)).map .unknownVariable)

/-- Declares the function that checks the constant `m`, if there is none yet,
and gives its name. A type that names a struct of the program is checked as
that of a variable, but for `Never` and that of a literal, which nothing declares, and
`type_of(e)`, which is checked where the variables of `e` are in scope. -/
def checkerOf (r : Reader) (sc : Scope) (m : Meaning) : M Name := do
  let .later key _ _ names within _ := m | pure ""
  if let some f := (← get).checkers.lookup key then return f
  let around ← takeExtra
  let (f, i) ← declareCheck within.name .used []
  let holding := (← get).holding
  modify fun st => { st with checkers := (key, f) :: st.checkers, holding := some [] }
  let wrong ← caught (do
      match ← compute r sc m with
      | .type t =>
        let ss := Ty.structNames t
        if !ss.isEmpty && !ss.any (fun s => isTypeOf s || ["Never", neverName].contains s || isLiteralType (.struct s) || isOpenFunction s) then
          -- The variables that its origins name are not in scope there.
          addExtra (.decl "check__type" (mapOrigins (fun k o => (k, if o matches .parts _ then .any else o)) t) none)
        if let .struct k := t then if let some e ← r.typeError k then addExtra (.expr (.call (← marked e) []))
      | .traits ks =>
        for k in ks do if let some e ← traitError? r { sc with names } k then addExtra (.expr (.call (← marked e) []))
      | .value e .unknown => if ← isCheck e then addExtra (.expr e)
      | _ => pure ()
      pure []) fun e => do pure [Stmt.expr (.call (← marked e) [])]
  let checks ← takeExtra
  modify fun st => { st with
    extra := around, holding
    checks := { st.checks with held := match st.holding with
      | none | some [] => st.checks.held
      | some fs => (f, fs) :: st.checks.held }
    out := setBody st.out (.func i) (if (checks ++ wrong).isEmpty then [.pass] else withUnseen st.unseen (checks ++ wrong)) }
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

/-- How many values of one constant may each need the next through a parameter,
as that of `B[B[A]].C` needs that of `B[A].C` when `C` is `Self.X.C + 1`. -/
def nestedLimit : Nat := 100

/-- The declaration of the member `k` of the type `t`, whatever the arguments of
the type are. -/
def memberKey (t : Ty) (k : Name) : M Name := do
  let s := match t with
    | .struct i => i
    | t => Print.tyText t
  pure s!"{(((← get).structs.lookup s).map (·.1)).getD s}.{k}"

/-- What `m` is, the constant that the declaration `c` gives: `force`, where
no constant names its own declaration, whatever its arguments. A function that
it calls may, as its body is read by itself, and so may a type that a parameter
stands for (`passed`), which the declaration does not name. -/
def forceOf (r : Reader) (sc : Scope) (c : Name) (m : Meaning) (passed : Bool := false) : M Meaning := do
  unless m matches .later .. do return m
  let around := sc.finding.count c
  if around > (if passed then nestedLimit else 0) then reject sc (.recursiveStruct c)
  force r { sc with finding := c :: sc.finding } m

/-- Whether a parameter in brackets of the declaration around `sc`, or of its
struct, stands for the type `t`. -/
def isGiven (sc : Scope) (t : Ty) : M Bool := do
  let holds (ms : List (Name × Meaning)) : Bool := ms.any fun
    | ("Self", _) => false
    | (_, .type u) => u == t
    | _ => false
  let own ← match sc.names.lookup "Self" with
    | some (.type (.struct s)) => pure (((← get).structs.lookup (heldStruct s)).elim [] (·.2))
    | _ => pure []
  pure (holds sc.names || holds own)

/-- The mark of the error `e` of a use of the constant that is `v`, whose own
errors come before it. -/
def markedUse (sc : Scope) (v : Expr) (e : CheckError) : M Name := do
  unless (← get).checking do reject sc e
  if ← isCheck v then addExtra (.expr v)
  marked e

/-- What the member `k` of the type `t` is, if it is known at compile time: a
parameter or a constant of its struct, or a constant that a trait gives it.
-/
def memberOf (t : Ty) (k : Name) : M (Option Meaning) := do
  let .struct i := t | pure none
  if let some sd := findStruct (← get).out i then
    if sd.archetype || sd.trait then return ← promised sd k
  let some (s, params) := (← get).structs.lookup (heldStruct i) | pure none
  if let some m := params.lookup k then return some ((← get).settled i m)
  let names := [("Self", Meaning.type t)]
  let keys := i ++ "."
  if let some m ← constantOf (some s) keys names k then return some m
  let some sd ← sourceStruct? s | pure none
  let has := ((findStruct (← get).out i).elim [] (·.conformances)).filter (!sd.conformances.contains ·)
  for tr in conformedTraits (← get).source { sd with conformances := sd.conformances ++ has } do
    if let some m ← constantOf (some tr.name) keys names k then return some m
  pure none

/-- Whether some struct or trait of the program has a parameter or a constant
named `k`. -/
def isMemberName (k : Name) : M Bool := do
  let p := (← get).source
  pure <| p.constants.any (fun c => c.owner.isSome && declaresName c.name k) ||
    p.signatures.any fun (s, sig) => p.structs.any (·.name == s) && sig.params.any (·.name == k)

/-- Rejects the expression `e`, which stands where a type is expected and is
none: a name that nothing declares is unknown. -/
def notType {α : Type} (sc : Scope) (e : Expr) : M α := do
  if let .place (.var x) := e then
    if (sc.names.lookup x).isNone && !(← get).source.constants.any (fun c => c.owner.isNone && c.name == x) then
      if let some x := unknownIn (← get) (.struct x) then reject sc (.unknownVariable x)
  if let .call "$type" [.list t []] := e then
    if let some x := unknownIn (← get) t then reject sc (.unknownVariable x)
  reject sc (.typeMismatch (.struct "AnyType") .int)

/-- The type that the expression `e` of the program has where it stands. -/
def typeOf (sc : Scope) (e : Expr) : M (Option Ty) := do
  return (← typeWhere (← get).out sc.within sc.wrap .unknown e).map (·.1)

/-- The markers of the methods of the traits of the program `p`. -/
def traitMethodMarkers (p : Program) : List (Name × Markers) :=
  p.markers.filter fun (key, _) => p.structs.any fun sd => sd.trait && key.startsWith (sd.name ++ ".")

/-- The error of a value that no constant may use. -/
def dynamicError (x : Name) : CheckError := .valueAsType x

/-- Whether the program `source` declares a struct or a function named `x`: one
that its declarations only name, such as `B[X]` for the `X` of another, has no
body of its own to check. The function or the type `Self` of a trait that holds
the body of a default method (`defaultName`) is declared where the trait is. -/
def declares (source : Program) (x : Name) : Bool :=
  let written := (x.splitOn "__of").headD x
  source.structs.any (·.name == written) || source.funs.any (·.name == written) ||
    source.structs.any fun sd => sd.trait &&
      (x == archetypeName sd.name "Self" || sd.methods.zipIdx.any fun (fd, k) => x == defaultName sd.name fd.name k)

end MojoGrimoire.Comptime
