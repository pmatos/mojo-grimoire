import MojoGrimoire.Comptime.Arguments

/-!
What the arguments of a call tell of the parameters in brackets, by their types
or by a conversion, and what the default values that the call uses tell
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What an argument or a first value `e` of the type `u` tells of the
parameters that the type `p` leaves open, when it converts to `p`: `3` to an
`Optional`, a literal of a list to a `Deque`, a `LinkedList`, a vector or, with one
element, a number, and any value by an `@implicit` initializer. `own` is the scope of `p`. -/
def matchConverted (r : Reader) (own : Scope) (p u : Ty) (e : Expr) (f : Found) : M Found := do
  let st ← get
  match p, u with
  | .fn ps g _, u => match appliedGeneric? g, ps.toList with
    | some "Optional", [(_, _, t)] => if u == .noneType then pure (f.names.foldl (·.add · (.type u)) f) else
      matchTy r own 100 t u f
    | some _, [(_, _, t)] => match u, e with
      | .array u _, .list .. => if isSequence p then matchTy r own 100 t u f else pure f
      | _, _ => pure f
    | _, _ => pure f
  | .struct s, .array u _ => match nameParts s, e with
    | some ("Scalar", [.brackets [(_, t)]]), .list _ [_] => match u with
      | .num v => matchArg r own 100 t (.value (st.dtypeOf v) dtypeTy) f
      | _ => pure f
    | some ("SIMD", [.brackets [(_, t), (_, k)]]), .list .. => do
      let some v := u.vector? | return f
      if k matches .place (.var _) then return f
      matchArg r own 100 t (.value (st.dtypeOf v.lane) dtypeTy) f
    | _, _ => pure f
  | .struct s, u => do
    let some (g, sig, given, pairs) ← appliedOf r own s | return f
    let some sd ← sourceStruct? g | return f
    for (fd, i) in (sd.earlierInits ++ sd.init.toList).zipIdx do
      if sd.implicitInits.contains i then
        if let some q := fd.params.find? (·.conv != .out) then
          let self : Scope := { names := given ++ [("Self", .family g given [])], within := declScope g, static := true }
          let found ← matchTy r self 100 q.ty (settledTy u) { names := (openFrom sig (given, [])).map (·.name) }
          if !found.got.isEmpty then
            return ← pairs.foldlM (init := f) fun f (x, e) => do
              if let some m := found.got.lookup x then return ← matchArg r own 100 e m f
              let some d := (sig.params.find? (·.name == x)).bind (·.default) | return f
              let q := (sig.params.find? (·.name == x)).getD { name := x, bounds := [] }
              let self := { self with names := found.got ++ self.names }
              matchArg r own 100 e (← argumentFor r self self q d) f
    pure f
  | _, _ => pure f

/-- The type of `e`, where the type `p` is expected: braces around one value are an
optional value that holds it where that is what `p` is, and else a set. -/
def givenTy (sc : Scope) (p : Ty) (e : Expr) : M (Option Ty) := do
  if let (some "Optional", .call f [x]) := (genericIn? p, e) then
    if f == setCall then return (← typeOf sc x).map (optionalOf <| settledTy ·)
  typeOf sc e

/-- What the type `u` of the argument or the first value `e` tells of the open
parameters that the type `p` names, by itself or by a conversion. -/
def matchOrConvert (r : Reader) (own : Scope) (p u : Ty) (e : Expr) (f : Found) : M Found := do
  if (literalParam? p).isSome then return (literalGiven? p e).elim f fun (x, m) => f.add x m
  let left (f : Found) := f.names.filter fun x => isOpened x && (f.got.lookup x).isNone && (Print.tyText p |> mentions x)
  let g ← matchTy r own 100 p u f
  if (left g).isEmpty then return g
  let g' ← matchConverted r own p u e { f with names := left f }
  if (left { g' with names := f.names }).isEmpty then pure { g' with names := f.names } else pure g

/-- The function that the argument `e` names, when the program has several of that
name and `onlyPlain` has chosen none of them. -/
def severalNamed? (sc : Scope) (e : Expr) : M (Option Name) := do
  let .place (.var x) := e | return none
  if isAmbiguousName x then return some (markedBaseName x)
  pure (if (← get).source.funs.countP (·.name == x) > 1 && (← typeOf sc e).isNone then some x else none)

/-- Whether the argument `e`, a function, is one that a variable holds, and not one
by its name. -/
def holdsFunction (sc : Scope) : Expr → Bool
  | .place p | .transfer p => (sc.names.lookup (placeRoot p)).any (·.isVariable)
  | _ => false

/-- What the arguments of a call, which stand in the scope `sc` beside the
types of the parameters that they fill, tell of the parameters in brackets
that these types name. -/
def inferFrom (r : Reader) (sc own : Scope) (filled : List (Ty × Expr)) (f : Found) : M Found := do
  let mut f := { f with filled := filled.map (·.1) }
  -- The errors of the arguments come before that of `None`, which may lack a trait (`valueLacks`).
  if filled.any (·.2 == .place (.var "None")) then
    for (_, e) in filled do
      if let some why ← r.wrong sc e then reject sc why
  for (p, e) in filled do
    if let some t := packTyName? p then
      if (← severalNamed? sc e).isSome then reject sc (.typeMismatch p .unknown)
      f := f.addToPack (paramName t) (((← typeOf sc e).map settledTy).getD .unknown)
      continue
    let left := f.names.filter fun x => (f.got.lookup x).isNone
    if left.isEmpty then continue
    -- The arguments are read in turn: one whose type is a member of a type
    -- parameter comes after the one that gives the parameter.
    if (Ty.structNames p).any fun s => left.any fun x => s.startsWith (x ++ ".") then
      reject sc (.typeMismatch p .unknown)
    if (Ty.structNames p).any (left.contains <| paramName ·) then
      if let some g ← severalNamed? sc e then reject sc (.ambiguousCall g)
    if let some u ← givenTy sc p e then
      -- A literal `[e₁, …]` is a list where a list is expected.
      let u := match p, e, u with
        | .list _, .list .unknown _, .array u _ => .list u
        | _, _, u => u
      let before := f
      f ← matchOrConvert r own p u e f
      if let (.struct x, .fn ..) := (p, u) then
        if (before.got.lookup (paramName x)).isNone && (← holdsThinFunction sc e) then f := { f with held := paramName x :: f.held }
      -- Each function has a type of its own, so a type parameter takes one function (#1918).
      if let (.struct x, .fn ..) := (p, u) then
        if holdsFunction sc e || filled.any fun (p', e') => p' == p && e' != e then
          f := { f with hidden := (paramName x, [heldFunction]) :: f.hidden }
      if let (.struct x, .method q m _) := (p, e) then
        if (before.got.lookup (paramName x)).isNone then
          if let some (.struct a) ← typeOf sc (.place q) then
            let st ← get
            if let some sd := (findStruct st.out a).filter (·.archetype) then
              f := { f with hidden := (paramName x, hiddenBounds st.source sd m) :: f.hidden }
    -- A call without a type has an error of its own, but for what has none by itself: `{}`, and
    -- `{v=1}`, a call of an instance that is still being made.
    else if e matches .call .. | .callValue .. then
      if let some why ← r.wrong sc e then
        let unmade := match why with
          | .invalidType _ => true
          | .unknownVariable x => isMadeInstance x
          | _ => false
        unless unmade do reject sc why
  pure f

/-- What the default values that a call with the arguments `args` of the
declaration `key` takes, whose parameters are `ps`, tell of the parameters in
brackets that the arguments leave open, unless they name one (#1689). `outer` are the names in scope
there. -/
def inferDefaults (r : Reader) (key : Name) (ps : List Param) (outer : List (Name × Meaning)) (args : List Expr)
    (f : Found) : M Found := do
  let source := (← get).source
  let some ds := source.defaults.lookup key | return f
  let names := args.map (splitKeyword · |>.1)
  let params := spreadKeywords names (spreadFormals names (formalParams source key ps))
  let .ok taken := bindArgs (params.map (·.2)) names | return f
  let mut f := f
  for ((q, _), i) in params.zip taken do
    if f.got.length == f.names.length then break
    if let (none, some e) := (i, (ds.lookup q.name).filter fun e => !f.names.any (Expr.names · e)) then
      if let some (x, m) := literalGiven? q.ty e then
        f := f.add x m
        continue
      if let .ok (.value _ u, st) := (r.meaning { names := outer, within := declScope key, static := true } .unknown e).run (← get) then
        let before ← get
        set st
        let found ← matchTy r { names := outer, within := declScope key, static := true } 100 q.ty (settledTy u) f
        -- A value that tells nothing, `[]`, is no value of its own either.
        if found.got.length == f.got.length then set before
        f := found
  pure f

end MojoGrimoire.Comptime
