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
  let copied {α : Type} (table : List (Name × α)) : List (Name × α) := ((table.lookup g).map (method, ·)).toList
  let shift (m : Markers) : Markers := { m with slash := m.slash.map (· + 1), star := m.star.map (· + 1) }
  modify fun st => { st with
    closures := (c, []) :: st.closures, openValues := (key, c) :: st.openValues, made := c :: st.made
    envs := (c, { names := have_.names ++ [("Self", .type (.struct c))], refs := ((st.envs.lookup g).getD {}).refs }) :: st.envs
    refs := (c, []) :: st.refs
    source := Program.indexed { st.source with
      structs := st.source.structs ++ [sd]
      signatures := (method, { have_.sig with claims := [] }) :: st.source.signatures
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

/-- The arguments `args` of a call that follows the parameters `want` of a function type, for a
function with the parameters `own`: a default value of the type stands where the call gives none.
Gives none when they do not fit. -/
def argumentsFor? (want own : List Formal) (args : List Expr) : Option (List Expr) := do
  let (names, values) := (args.map splitKeyword).unzip
  if want.any (·.takesMany) then return args
  let taken ← (bindArgs want names).toOption
  guard (own.length == taken.length)
  let given := (own.zip (want.zip taken)).map fun (f, w, i) => (f, (i.bind (values[·]?)) <|> w.default)
  let plain := given.takeWhile fun (f, e) => e.isSome && f.kind != .keyword
  let named := (given.drop plain.length).filterMap fun (f, e) => e.map (keywordArg f.name ·)
  some (plain.filterMap (·.2) ++ named)

/-- The arguments in brackets `args` of such a call, for the parameters `own` of the function. -/
def bracketsFor? (want own : List CtParam) (args : List BracketArg) : Option (List BracketArg) := do
  let given ← (assignArgs "" want args).toOption
  -- A default value may name the parameters before it.
  let named (es : List (Name × Expr)) (e : Expr) : Expr := e |> Parse.Expr.mapIn id fun
    | .place (.var x) => (es.lookup x).getD (.place (.var x))
    | e => e
  let filled := given.foldl (init := ([] : List (CtParam × List Expr))) fun acc (w, es) =>
    let before := acc.filterMap fun (p, es) => es.head?.map (p.name, ·)
    acc ++ [(w, if es.isEmpty then w.default.toList.map (named before) else es)]
  let pairs := (filled.zip own).map fun ((w, es), p) => (p, w.kind == .variadic, es)
  let step (acc : List BracketArg × Bool) (p : CtParam) (many : Bool) (es : List Expr) : List BracketArg × Bool :=
    let (out, byName) := acc
    if many then (out ++ es.map (none, ·), byName) else match es with
      | [] => (out, true)
      | e :: _ => (out ++ [(if byName || !p.kind.byPosition then some p.name else none, e)], byName)
  some (pairs.foldl (fun acc (p, many, es) => step acc p many es) ([], false)).1

/-- What a call of `x` with `brackets` and `args` is for the declaration that it runs, whose
parameters in brackets are `own` and whose others a call sees as `formals`: where the function type
with parameters `t` says how it is called (`calledByType`), these take its names, its markers and
its default values. -/
def throughType (sc : Scope) (x : Name) (t : Option Ty) (own : List CtParam) (formals : List Formal)
    (brackets : List BracketArg) (args : List Expr) : M (List BracketArg × List Expr) := do
  let some (.struct k) := t | return (brackets, args)
  let some (sig, _, .fn ps .., _) := (← get).openTypes.lookup k | return (brackets, args)
  let written (ps : List Formal) : List Formal := ps.zipIdx.map fun (f, i) => if f.name == "" then { f with name := s!"$a{i}" } else f
  match bracketsFor? sig.params (writtenFirst own) brackets, argumentsFor? (written ps.formals) formals args with
  | some brackets, some args => pure (brackets, args)
  | _, _ => reject sc (.arityMismatch x sig.params.length brackets.length)

/-- What such a call of the function `m` runs, which the parameter in brackets `x` is or a constant
of the type `held`. -/
def throughFunction (sc : Scope) (x : Name) (m : Meaning) (held : Option Ty) (brackets : List BracketArg)
    (args : List Expr) : M (List BracketArg × List Expr) := do
  if !sc.callsByBound && held.isNone then return (brackets, args)
  let .family g given closed := m | return (brackets, args)
  let source := (← get).source
  let some fd := source.funs.find? (·.name == g) | return (brackets, args)
  let sig := (signature? source (signatureKey none g 0)).getD {}
  let left := sig.params.filter fun p => (given.lookup p.name).isNone && !closed.contains p.name
  let t := held <|> match sc.names.lookup (calledBy x) with
    | some (.type t) => some t
    | _ => none
  throughType sc x t left ((formalParams source g fd.params).map (·.2)) brackets args

/-- What such a call of the value at `p`, of the struct `s`, whose `__call__` has parameters in brackets, runs. -/
def throughValue (sc : Scope) (p : Place) (s : Name) (brackets : List BracketArg) (args : List Expr) :
    M (List BracketArg × List Expr) := do
  if !sc.callsByBound then return (brackets, args)
  let some (have_, key, ps) ← openCall? s | return (brackets, args)
  let source := (← get).source
  let all := (((source.structs.find? (·.name ++ ".__call__" == key)).bind (·.methods.find? (·.name == "__call__"))).map (·.params)).getD []
  throughType sc s (← calledAt? sc p s) have_.sig.params (((formalParams source key all).map (·.2) |>.drop 1).take ps.length) brackets args

/-- What the argument `e` is that is given for a parameter of a type that the bound `k`, a function type
with parameters, has: a function with parameters is a value there. Gives none for any other value. -/
def openArgument? (r : Reader) (sc : Scope) (e : Expr) (k : Name) : M (Option Expr) := do
  let some m ← openNamed? r sc e | return none
  -- A constant of a `thin` type is a value of that type, which is no closure.
  if (heldType? m).2.isSome then reject sc (.typeMismatch (.struct k) .unknown)
  let some e ← openValue? r sc m k | reject sc (.typeMismatch (.struct k) .unknown)
  pure (some e)

end MojoGrimoire.Comptime
