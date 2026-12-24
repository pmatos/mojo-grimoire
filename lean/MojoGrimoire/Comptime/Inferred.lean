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

/-- What the type `u` of the argument or the first value `e` tells of the open
parameters that the type `p` names, by itself or by a conversion. -/
def matchOrConvert (r : Reader) (own : Scope) (p u : Ty) (e : Expr) (f : Found) : M Found := do
  let left (f : Found) := f.names.filter fun x => isOpened x && (f.got.lookup x).isNone && (Print.tyText p |> mentions x)
  let g ← matchTy r own 100 p u f
  if (left g).isEmpty then return g
  let g' ← matchConverted r own p u e { f with names := left f }
  if (left { g' with names := f.names }).isEmpty then pure { g' with names := f.names } else pure g

/-- What the arguments of a call, which stand in the scope `sc` beside the
types of the parameters that they fill, tell of the parameters in brackets
that these types name. -/
def inferFrom (r : Reader) (sc own : Scope) (filled : List (Ty × Expr)) (f : Found) : M Found := do
  let mut f := { f with filled := filled.map (·.1) }
  for (p, e) in filled do
    if let some t := packTyName? p then
      f := f.addToPack (paramName t) (((← typeOf sc e).map settledTy).getD .unknown)
      continue
    if f.names.all fun x => (f.got.lookup x).isSome then continue
    if let some u ← typeOf sc e then
      -- A literal `[e₁, …]` is a list where a list is expected.
      let u := match p, e, u with
        | .list _, .list .unknown _, .array u _ => .list u
        | _, _, u => u
      f ← matchOrConvert r own p u e f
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
      if let .ok (.value _ u, st) := (r.meaning { names := outer, within := declScope key, static := true } .unknown e).run (← get) then
        let before ← get
        set st
        let found ← matchTy r { names := outer, within := declScope key, static := true } 100 q.ty (settledTy u) f
        -- A value that tells nothing, `[]`, is no value of its own either.
        if found.got.length == f.got.length then set before
        f := found
  pure f

end MojoGrimoire.Comptime
