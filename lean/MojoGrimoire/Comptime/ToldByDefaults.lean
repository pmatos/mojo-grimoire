import MojoGrimoire.Comptime.Inferred
import MojoGrimoire.Comptime.Parameters

/-!
What the default values that a call uses tell of the parameters in brackets, by their types
(#1689, #2508, `tests/sweep/comptime-params/README.md`, point 3).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the expression `e` names the parameter `x`, by itself or in brackets: not in a text, as a member
or before `=`. -/
def namesParameter (x : Name) (e : Expr) : Bool :=
  let toks := ((lex (Print.exprText 0 e)).toOption.getD []).map (·.tok)
  let rec go : List Tok → Bool
    | .ident "Self" :: .sym "." :: .ident y :: ts => y == x || go ts
    | .sym "." :: .ident _ :: ts | .ident _ :: .sym "=" :: ts => go ts
    | .ident y :: ts => y == x || go ts
    | _ :: ts => go ts
    | [] => false
  Expr.names x e || go toks

/-- The generic type or the struct with parameters that the type `t` applies. -/
def appliedBy? (st : State) (t : Ty) : Option Name :=
  match t with
  | .num _ => some "Scalar"
  | .struct s => if t.vector?.isSome then some "SIMD" else ((st.structs.lookup (heldStruct s)).map (·.1)).or (genericIn? t)
  | _ => genericIn? t

/-- Whether `m` is a type or a value made of one of the unknown ones `unknown` (`unknownParams`), where `st` has
the values that `before` did not have. -/
def namesUnknown (before st : State) (unknown : List (Name × Meaning)) : Nat → Meaning → Bool
  | n + 1, .type t =>
    (Ty.structNames t).any (fun s => unknown.any fun | (_, .type (.struct a)) => a == s | _ => false) ||
      (((appliedBy? st t).bind (valuesOf st · t)).getD []).any fun (_, m) => namesUnknown before st unknown n m
  | _, .value e _ => (Expr.callNames e).any (fun f => st.symbols.any (·.2 == f) && !before.symbols.any (·.2 == f)) ||
    unknown.any fun | (_, .value v _) => e == v | _ => false
  | _, _ => false

/-- Whether a type is a parameter in brackets for which `names` have a type: `X`, or `Self.X`. -/
def isToldType (st : State) (names : List (Name × Meaning)) : Ty → Bool
  | .struct x => ((names ++ selfParameters st names).lookup x).any (· matches .type _)
  | _ => false

/-- The type of the default value `e` of the parameter `q` of the declaration `key`, which names parameters in
brackets that `f` does not know, if one tells it for all their values, or the error of a type
that names one: the parameter in brackets that is the type of `q` cannot be that, and is another type if it is told
(#2508). -/
def typeWithUnknown? (r : Reader) (sc : Scope) (key : Name) (outer : List (Name × Meaning)) (q : Param) (e : Expr)
    (f : Found) : M (Option Ty) := do
  let before ← get
  let known := f.got ++ f.bound ++ outer
  let read : M (Option Ty × List (Name × Meaning)) := do
    let unknown ← unknownParams r s!"{key}__told{before.out.structs.length}" { params := f.params.filter fun p => (f.got.lookup p.name).isNone } known
    let own : Scope := { names := unknown ++ known, within := declScope key, static := true }
    pure ((← typeOf own (← r.expr own e)).map settledTy, unknown)
  let .ok ((some u, unknown), st) := read.run before | return none
  if namesUnknown before st unknown 100 (.type u) then
    if isToldType st known q.ty then reject sc (.typeMismatch q.ty u)
    let own : Scope := { names := known, within := declScope key, static := true }
    let .ok (told, st) := (matchTy r own 100 q.ty u f).run st | return none
    let same (x : Name) (m : Meaning) : Bool := match m, unknown.lookup x with
      | .type t, some (.type u) => t == u
      | .value .., some (.value ..) => true
      | _, _ => false
    if told.got.any fun (x, m) => (f.got.lookup x).isNone && !same x m && namesUnknown before st unknown 100 m then
      reject sc (.typeMismatch q.ty u)
    return none
  -- What is made for the unknown values goes, unless the type needs a struct made there.
  let made (st : State) (s : Name) : Bool := (findStruct st.out s).isSome || (st.structs.lookup (heldStruct s)).isSome
  if (Ty.structNames u).any fun s => made st s && !made before s then set { st with extra := before.extra }
  return some u

/-- What the default value `e` of the parameter `q` of the declaration `key` tells of the parameters in
brackets that are open, by its type (#1689). `outer` are the names in scope there. A `lambda` may also name
what `around` has, and tells nothing while its type names a parameter that is open (#2504). `bounds` are the
parameters in brackets of the declaration, for a function that has its own (`openDefault`). -/
def toldByDefault (r : Reader) (sc : Scope) (key : Name) (outer : List (Name × Meaning)) (q : Param) (e : Expr) (f : Found)
    (bounds : List CtParam := []) (around : List (Name × Meaning) := []) : M Found := do
  let isOpen (x : Name) : Bool := (f.got.lookup x).isNone
  let isLambda := e.lambda?.isSome
  let own : Scope := { names := f.got ++ f.bound ++ outer ++ (if isLambda then around else []), within := declScope key, static := true }
  if f.names.any fun x => isOpen x && (namesParameter x e || usesName x e) then
    let told := isToldType (← get) own.names q.ty
    unless told || f.names.any (fun x => isOpen x && mentions x (Print.tyText q.ty)) do return f
    if isLambda then
      -- A type of it that names such a parameter waits for the value of that.
      let .ok (some u, st) := (typeWithUnknown? r sc key outer q e f).run (← get) | return f
      set st
      return ← if told then pure f else matchTy r own 100 q.ty u f
    return ← (← typeWithUnknown? r sc key outer q e f).elim (pure f) fun u => if told then pure f else matchTy r own 100 q.ty u f
  if let some (x, m) := literalGiven? q.ty e then return f.add x m
  let before ← get
  let read : M Meaning := do
    match ← r.meaning own .unknown e with
    | .value v .unknown => return .value v ((namedFunctionTy? (← get).out v).getD .unknown)
    | m@(.family ..) => return ← openDefault r own bounds q.ty m
    | m => return m
  let .ok (.value _ u, st) := read.run before | return f
  set st
  let found ← matchTy r own 100 q.ty (settledTy u) f
  -- A value that tells nothing, `[]`, is no value of its own either.
  if found.got.length == f.got.length then set before
  pure found

/-- What the parameters `before` of the declaration `key` tell of those in brackets, in order, each with its argument
in the scope `sc`, or none where it takes its default value. `own` is the scope of their types, and `outer`
are the names in scope at the declaration. -/
def toldInOrder (r : Reader) (sc own : Scope) (key : Name) (outer : List (Name × Meaning))
    (before : List (Param × Option Expr)) (f : Found) : M Found := do
  let ds := ((← get).source.defaults.lookup key).getD []
  before.foldlM (init := f) fun f (q, e) => match e, ds.lookup q.name with
    | some e, _ => inferFrom r sc own [(q.ty, e)] f
    | none, some e => toldByDefault r sc key outer q e f
    | none, none => pure f

/-- What the default values that a call with the arguments `args` of the
declaration `key` takes, whose parameters are `ps`, tell of the parameters in
brackets that the arguments leave open (`toldByDefault`). `outer` are the names in scope
there. One that names a parameter in brackets has of these what stood `before` the arguments and what the
parameters before its own tell, by `filled` or by theirs. With `ahead`, only the values that stand before each
argument for the same parameters tell something. `bounds` and `around` are for `toldByDefault`. -/
def inferDefaults (r : Reader) (sc own : Scope) (key : Name) (ps : List Param) (outer : List (Name × Meaning)) (args : List Expr)
    (filled : List (Ty × Expr)) (before f : Found) (ahead : Bool := false) (bounds : List CtParam := [])
    (around : List (Name × Meaning) := []) : M Found := do
  let source := (← get).source
  let some ds := source.defaults.lookup key | return f
  let (names, values) := (args.map splitKeyword).unzip
  let params := spreadKeywords names (spreadFormals names (formalParams source key ps))
  let .ok taken := bindArgs (params.map (·.2)) names | return f
  let all := (params.map (·.1)).zip (taken.map fun i => i.bind (values[·]?))
  let mut f := f
  let named (q : Param) : List Name :=
    let types := (Ty.structNames q.ty).map paramName
    f.names.filter fun x => types.contains x || mentions x (Print.tyText q.ty)
  let mut given : List Name := []
  for ((q, a), k) in all.zipIdx do
    if f.got.length == f.names.length then break
    if ahead then
      if a.isSome then given := named q ++ given
      if (named q).any given.contains then continue
    let (none, some e) := (a, ds.lookup q.name) | continue
    if !before.names.any (namesParameter · e) then f ← toldByDefault r sc key outer q e f bounds around else
      -- A receiver is among `filled` alone.
      let receiver := filled.filter fun (_, e) => !values.contains e
      let known ← toldInOrder r sc own key outer (all.take k) (← inferFrom r sc own receiver before)
      -- Without a value for each that it names, the call has the error of that one.
      let never (p : CtParam) : Bool := p.default.isNone && ((known.got ++ f.got).lookup p.name).isNone && namesParameter p.name e
      if known.params.any never then continue
      f := (← toldByDefault r sc key outer q e known bounds around).got.foldl (fun f (x, m) => f.add x m) f
  pure f

/-- Rejects a call with the arguments `args` that takes a `lambda` as the default value of a parameter
whose type is a type parameter that something else gives: `f` tells what the brackets give, and
another parameter of `ps` has a type of its own. -/
def refuseSharedLambda (sc : Scope) (key : Name) (ps : List Param) (args : List Expr) (f : Found) : M Unit := do
  let source := (← get).source
  let ds := ((source.defaults.lookup key).getD []).filter (·.2.lambda?.isSome)
  if ds.isEmpty then return
  let names := args.map (splitKeyword · |>.1)
  let params := spreadKeywords names (spreadFormals names (formalParams source key ps))
  let .ok taken := bindArgs (params.map (·.2)) names | return
  for ((q, _), i) in params.zip taken do
    if let (none, some _, .struct x) := (i, ds.lookup q.name, q.ty) then
      if f.names.contains (paramName x) then
        if (f.got.lookup (paramName x)).isSome || (ps.countP (·.ty == q.ty)) > 1 then reject sc (.typeMismatch q.ty .unknown)

/-- What the arguments `args` of a call of the declaration `key`, which fill its parameters `ps` as
`filled` says, and the default values that it takes tell of the parameters in brackets, in the order
of `ps`: a default value before an argument tells first (#1689). -/
def inferCall (r : Reader) (sc own : Scope) (key : Name) (ps : List Param) (args : List Expr)
    (filled : List (Ty × Expr)) (f : Found) (outer : List (Name × Meaning) := own.names) : M Found := do
  refuseSharedLambda sc key ps args f
  let source := (← get).source
  let bounds := ((signatureOf source key).elim [] (·.params)) ++
    ((signature? source ((key.splitOn ".").headD "")).elim [] (·.params))
  let ahead ← inferDefaults r sc own key ps outer args filled f f true bounds own.names
  inferDefaults r sc own key ps outer args filled f (← inferFrom r sc own filled ahead) false bounds own.names

end MojoGrimoire.Comptime
