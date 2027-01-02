import MojoGrimoire.Comptime.Captures
import MojoGrimoire.Comptime.OpenFunctions

/-!
A function with parameters in brackets as a value (#2504): where a type parameter is bounded by a
function type with parameters, it is a closure that captures nothing. A call through the type
follows the names, the markers and the default values of the type
(`tests/sweep/lambda-forms-types/README.md`, points 3 and 4 of rule C).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value that the open function `m` is where the type `k`, a trait, is expected: the closure
that captures nothing and runs its body. Gives none when it does not fit. -/
def openValue? (r : Reader) (sc : Scope) (m : Meaning) (k : Name) : M (Option Expr) := do
  let some (want, _) ← openSignature? k | return none
  let some (have_, g, fd) ← openFunctionOf? sc m true | return none
  -- A parameter in brackets that is a function fits no bound (`fp_function_param`).
  let around : Scope := { names := have_.names, within := declScope g, static := true }
  if (← get).typedFuns.contains g then return none
  if ← have_.sig.params.anyM fun p => return (← paramTy r around p) matches some (.fn ..) then return none
  if !(← fitsOpen r want have_ false) then return none
  let st ← get
  let key := k ++ " " ++ meaningText st.table m
  if let some c := st.openValues.lookup key then return some (.call c [])
  modify fun st => { st with fresh := st.fresh + 1 }
  let c ← nameInFile sc (closureStart ++ toString st.fresh)
  -- The checks have read the body of the function where it stands.
  -- A method with its receiver as an argument has a `self` of its own.
  let self := if fd.params.any (·.name == "self") then "self__closure" else "self"
  let call : FunDecl := { fd with
    name := "__call__", params := ⟨.read, self, .struct c⟩ :: fd.params, body := if st.checking then stubBody else fd.body }
  let made : FunDecl := { name := "__init__", params := [⟨.out, "self", .struct c⟩], result := .noneType, body := [.pass] }
  let sd : StructDecl :=
    { name := c, fields := [], copying := .implicit, fieldwiseInit := false, init := some made, deinit := none
      methods := [call], registerPassable := true, conformances := [trivialTrait] }
  let method := c ++ ".__call__"
  -- What the types of the arguments ask of the parameters that they leave open stays.
  let claims := have_.sig.claims.filter fun c => (exprUses [] c).any isOpened
  let copied {α : Type} (table : List (Name × α)) : List (Name × α) := ((table.lookup g).map (method, ·)).toList
  let shift (m : Markers) : Markers := { m with slash := m.slash.map (· + 1), star := m.star.map (· + 1) }
  modify fun st => { st with
    closures := (c, []) :: st.closures, openValues := (key, c) :: st.openValues, made := c :: st.made
    envs := (c, { names := have_.names ++ [("Self", .type (.struct c))], refs := ((st.envs.lookup g).getD {}).refs }) :: st.envs
    refs := (c, []) :: st.refs
    source := Program.indexed { st.source with
      structs := st.source.structs ++ [sd]
      signatures := (method, { have_.sig with claims }) :: st.source.signatures
      defaults := st.source.defaults ++ copied st.source.defaults
      markers := st.source.markers ++ (copied st.source.markers).map fun (x, m) => (x, shift m) } }
  let c ← requestStruct r c []
  pure (some (.call c []))

/-- The default value `m`, a function with parameters in brackets, of a parameter of the type `t`, which
a function type with parameters among the bounds of `ps` bounds: that value with its type. -/
def openDefault (r : Reader) (sc : Scope) (ps : List CtParam) (t : Ty) (m : Meaning) : M Meaning := do
  let .struct x := t | return m
  let some p := ps.find? (·.name == paramName x) | return m
  let ks ← boundsOf r sc p
  let some k := ks.find? fun k => isOpenFunction k | return m
  match ← openValue? r sc m k with
  | some e@(.call c _) => pure (.value e (.struct c))
  | _ => reject sc (.typeMismatch t .unknown)

/-- The arguments in brackets `args` of such a call, for the parameters `own` of the function. `told` are
the values that earlier brackets gave parameters of the type. -/
def bracketsFor? (want own : List CtParam) (args : List BracketArg) (told : List (Name × Meaning) := []) : Option (List BracketArg) := do
  let given ← (assignArgs "" want args).toOption
  -- A default value may name the parameters before it.
  let named (es : List (Name × Expr)) (e : Expr) : Expr := e |> Parse.Expr.mapIn id fun
    | .place (.var x) => (es.lookup x).getD (.place (.var x))
    | e => e
  let told := told.filterMap fun
    | (x, .value e _) => some (x, e)
    | (x, .type t) => some (x, .call "$type" [.list t []])
    | _ => none
  let filled := given.foldl (init := ([] : List (CtParam × List Expr))) fun acc (w, es) =>
    let before := acc.filterMap fun (p, es) => es.head?.map (p.name, ·)
    acc ++ [(w, if es.isEmpty then w.default.toList.map (named (before ++ told)) else es)]
  let pairs := (filled.zip own).map fun ((w, es), p) => (p, w.kind == .variadic, es)
  let step (acc : List BracketArg × Bool) (p : CtParam) (many : Bool) (es : List Expr) : List BracketArg × Bool :=
    let (out, byName) := acc
    if many then (out ++ es.map (none, ·), byName) else match es with
      | [] => (out, true)
      | e :: _ => (out ++ [(if byName || !p.kind.byPosition then some p.name else none, e)], byName)
  some (pairs.foldl (fun acc (p, many, es) => step acc p many es) ([], false)).1

/-- The names `ps` of a function type, where one that has none gets one that no argument can name. -/
def typeFormals (ps : FnParams) : List Formal :=
  ps.formals.zipIdx.map fun (f, i) => if f.name == "" then { f with name := s!"$a{i}" } else f

/-- What a call of `x` with `brackets` and `args` is for the declaration that it runs, whose
parameters in brackets are `own` and whose others a call sees as `formals`: where the function type
with parameters `t` says how it is called, these take its names, its markers and
its default values. -/
def throughType (sc : Scope) (x : Name) (t : Option Ty) (own : List CtParam) (formals : List Formal)
    (brackets : List BracketArg) (args : List Expr) : M (List BracketArg × List Expr) := do
  let some (.struct k) := t | return (brackets, args)
  let some (sig, _, .fn ps .., _) := (← get).openTypes.lookup k | return (brackets, args)
  match bracketsFor? sig.params (writtenFirst own) brackets, ← argumentsFor? (typeFormals ps) formals args with
  | some brackets, some args => pure (brackets, args)
  | _, _ => reject sc (.arityMismatch x sig.params.length brackets.length)

/-- What such a call of the function `m`, named `x`, runs, which was declared with the type `held`. -/
def throughFunction (sc : Scope) (x : Name) (m : Meaning) (held : Option HeldAs) (brackets : List BracketArg)
    (args : List Expr) : M (Meaning × List BracketArg × List Expr) := do
  let (some h, .family g ..) := (held, m) | return (m, brackets, args)
  let st ← get
  let some fd := st.source.funs.find? (·.name == g) | return (m, brackets, args)
  let some (sig, _, .fn ps .., _) := st.openTypes.lookup h.type | return (m, brackets, args)
  let left := (heldPairs st m h).filter fun (p, _) => (h.given.lookup p.name).isNone
  match bracketsFor? (left.map (·.1)) (left.map (·.2)) brackets h.given,
      ← argumentsFor? (typeFormals ps) ((formalParams st.source g fd.params).map (·.2)) args with
  | some brackets, some args => pure (settledHeld st m h, brackets, args)
  | _, _ => reject sc (.arityMismatch x sig.params.length brackets.length)

/-- What such a call of the value of `c`, of the struct `s`, whose `__call__` has parameters in brackets, runs. -/
def throughValue (sc : Scope) (c : Expr) (s : Name) (brackets : List BracketArg) (args : List Expr) :
    M (List BracketArg × List Expr) := do
  if !sc.callsByBound then return (brackets, args)
  let some (have_, key, ps) ← openCall? s | return (brackets, args)
  let source := (← get).source
  let all := (((source.structs.find? (·.name ++ ".__call__" == key)).bind (·.methods.find? (·.name == "__call__"))).map (·.params)).getD []
  throughType sc s (← calledAt? sc c s) have_.sig.params (((formalParams source key all).map (·.2) |>.drop 1).take ps.length) brackets args

/-- What the argument `e` is that is given for a parameter of a type that the bound `k`, a function type
with parameters, has: a function with parameters is a value there. Gives none for any other value. -/
def openArgument? (r : Reader) (sc : Scope) (e : Expr) (k : Name) : M (Option Expr) := do
  let some m ← openNamed? r sc e | return none
  -- A constant of a `thin` type is a value of that type, which is no closure.
  if (heldType? m).2.isSome then reject sc (.typeMismatch (.struct k) .unknown)
  let some e ← openValue? r sc m k | reject sc (.typeMismatch (.struct k) .unknown)
  pure (some e)

/-- The type of the value `e` of compile time, when it is the name of a function of the program `out`. -/
def namedFunctionTy? (out : Program) (e : Expr) : Option Ty :=
  match e with
  | .place (.var f) => (findFun out f).map (functionTy out)
  | _ => none

/-- The type `t`, written in brackets in the scope `sc`, as the parameter `p` has it, whose bounds are read in the
scope `own`: where a function type bounds `p`, the type of a function of the program, `type_of(f)`, is that of `f` as a
value of this function type (#2504). -/
def typeAsBound (r : Reader) (sc own : Scope) (p : CtParam) (t : Ty) : M Ty := do
  let some f := typedFunction? t | return t
  let f : Expr := .place (.var f)
  let ks ← boundsOf r own p
  let st ← get
  if let some k := ks.find? fun k => (st.openTypes.lookup k).isSome then
    if let some (.call c _) ← openArgument? r { sc with names := [] } f k then return .struct c
  else if ks.any isFunctionTrait then
    let _ ← r.meaning { sc with names := [] } .unknown f
    return (namedFunctionTy? (← get).out f).getD t
  pure t

end MojoGrimoire.Comptime
