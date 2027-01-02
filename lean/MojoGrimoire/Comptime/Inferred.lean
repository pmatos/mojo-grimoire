import MojoGrimoire.Comptime.Arguments
import MojoGrimoire.Comptime.MemberValues
import MojoGrimoire.Comptime.OpenValues

/-!
What the arguments of a call tell of the parameters in brackets, by their types
or by a conversion (`tests/sweep/comptime-params/README.md`).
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
      if (ownParam? k).any f.names.contains then return f
      matchArg r own 100 t (.value (st.dtypeOf v.lane) dtypeTy) f
    | _, _ => pure f
  | .struct s, .bool => match nameParts s with
    -- A `Bool` is one lane, and tells the type also of several, which it does not fill.
    | some ("SIMD", [.brackets [(_, t), (_, k)]]) =>
      if (ownParam? k).any f.names.contains then pure f else matchArg r own 100 t (.value (st.dtypeOf .bool) dtypeTy) f
    | some ("Scalar", [.brackets [(_, t)]]) => matchArg r own 100 t (.value (st.dtypeOf .bool) dtypeTy) f
    | _ => implicitlyMade s u
  | .struct s, u => implicitlyMade s u
  | _, _ => pure f
where
  /-- What an `@implicit` initializer of the struct `s` that takes a value of the type `u` tells. -/
  implicitlyMade (s : Name) (u : Ty) : M Found := do
    let some (g, sig, given, pairs) ← appliedOf r own s | return f
    let some sd ← sourceStruct? g | return f
    for (fd, i) in (sd.earlierInits ++ sd.init.toList).zipIdx do
      if sd.implicitInits.contains i then
        if let some q := fd.params.find? (·.conv != .out) then
          let self : Scope := { names := given ++ [("Self", .family g given [])], within := declScope g, static := true }
          let found ← matchTy r self 100 q.ty (settledTy u) (.of (openFrom sig (given, [])))
          if !found.got.isEmpty then
            return ← pairs.foldlM (init := f) fun f (x, e) => do
              if let some m := found.got.lookup x then return ← matchArg r own 100 e m f
              let some d := (sig.params.find? (·.name == x)).bind (·.default) | return f
              let q := (sig.params.find? (·.name == x)).getD { name := x, bounds := [] }
              let self := { self with names := found.got ++ self.names }
              matchArg r own 100 e (← argumentFor r self self q d) f
    pure f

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
  -- The lanes of a vector tell its parameters also when these have names.
  let vector := match p with
    | .struct s => (nameParts s).any fun (g, _) => g == "SIMD" || g == "Scalar"
    | _ => false
  let left (f : Found) := f.names.filter fun x => (vector || isOpened x) && (f.got.lookup x).isNone && (Print.tyText p |> mentions x)
  let g ← matchTy r own 100 p u f
  if (left g).isEmpty then return g
  let g' ← matchConverted r own p u e { f with names := left f }
  if (left { g' with names := f.names }).isEmpty then pure { g' with names := f.names } else pure g

/-- The initializers of the struct `s` as written, by their names in
`Program.defaults` with their parameters: its fields for the one that
`@fieldwise_init` gives. -/
def initParams (sd : StructDecl) : List (Name × List Param) :=
  let inits := (sd.earlierInits ++ sd.init.toList).zipIdx
  (if sd.fieldwiseInit then [("", sd.fields.map fun (f, t) => ⟨.read, f, t⟩)] else []) ++
    inits.map fun (fd, i) => (overloadName (sd.name ++ ".__init__") i, fd.params)

/-- What the braces `e` hold, `{x=e}` or `{e}`, also where they ask for their type, if it is such braces. -/
def heldInBraces? : Expr → Option (List Expr)
  | .call f es =>
    if f == askedBraces then some es.dropLast
    else if f == namedBraces || f == setCall || f == dictCall && es.isEmpty then some es else none
  | _ => none

/-- What braces that hold `es`, an argument, tell of the parameters that the type `p` leaves open (#1917): for a struct
with parameters, what `es` tell as the arguments of the first initializer that they fill; for an `Optional`,
what the one value does; and else what a set of these values does. Braces with names have no type of their own, so
they are no argument for a type parameter that no argument before them gives. -/
def matchBraces (r : Reader) (sc own : Scope) (p : Ty) (es : List Expr) (f : Found) : M Found := do
  if let .struct s := p then
    if let some (g, sig, _, pairs) ← appliedOf r own s then
      -- A number of lanes that the type names decides what the first value tells.
      let mut known : List (Name × Meaning) := []
      for (x, e) in pairs do
        if let some q := sig.params.find? (·.name == x) then
          if !f.names.any (mentions · (Print.exprText 0 e)) then known := known ++ [(x, ← argumentFor r own own q e)]
      if let some sd := (← sourceStruct? g).filter fun sd => !isLibraryName sd.name && !libraryGenerics.any (·.1 == g) then
        let inner : Scope := { names := [("Self", .family g [] [])], within := declScope g }
        let source := (← get).source
        for (key, ps) in initParams sd do
          if let .ok given := filledBy source key ps es then
            let mut found : Found := .of (sig.params.filter fun p => (known.lookup p.name).isNone) known
            for (q, e) in given do
              if let some u ← typeOf sc e then
                let q := heldMembers source sd 100 q
                let before := found.got.length
                found ← matchOrConvert r inner q u e found
                if found.got.length == before then found ← matchConverted r inner q u e found
            if !found.got.isEmpty then
              return ← pairs.foldlM (init := f) fun f (q, e) => match found.got.lookup q with
                | some m => matchArg r own 100 e m f
                | none => pure f
        return f
  if es.any fun e => (splitKeyword e).1.isSome then reject sc (.typeMismatch p .unknown)
  if let (.fn _ g _, e :: more) := (p, es) then
    if appliedGeneric? g == some "Optional" then
      unless more.isEmpty do reject sc (.noMatchingInit p)
      return ← (← typeOf sc e).elim (pure f) (matchConverted r own p · e f)
  let some u ← typeOf sc (.call setCall es) | return f
  matchTy r own 100 p u f

/-- The function or the static method that the argument `e` names, when the program has several of that
name and `onlyPlain` has chosen none of them. -/
def severalNamed? (sc : Scope) (e : Expr) : M (Option Name) := do
  if let .place (.field (.var s) m) := e then
    if (sc.names.lookup s).isSome then return none
    return if (← sourceStruct? s).any fun sd => sd.methods.countP (·.name == m) > 1 then some m else none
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
      let given := (← typeOf sc e).map settledTy
      if given.isNone then rejectOwn e
      f := f.addToPack (paramName t) (given.getD .unknown)
      continue
    let left := f.names.filter fun x => (f.got.lookup x).isNone
    if left.isEmpty then continue
    -- The arguments are read in turn: one whose type is a member of a type
    -- parameter comes after the one that gives the parameter.
    if (Ty.structNames p).any fun s => left.any fun x => s.startsWith (x ++ ".") then
      reject sc (.typeMismatch p .unknown)
    if (Ty.structNames p).any fun s => left.contains (paramName ((s.dropPrefix? "*").elim s (·.toString))) then
      if let some g ← severalNamed? sc e then reject sc (.ambiguousCall g)
    if let some es := heldInBraces? e then
      if left.any fun x => Print.tyText p |> mentions x then
        f ← matchBraces r sc own p es f
        continue
    if let some u ← madeTy? p e then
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
    else if e matches .call .. | .callValue .. then rejectOwn e
  pure f
where
  /-- Rejects the argument `e` for its own error, unless it only waits for an instance. -/
  rejectOwn (e : Expr) : M Unit := do
    if let some why ← r.wrong sc e then
      let unmade := match why with
        | .invalidType _ => true
        | .unknownVariable x => isMadeInstance x
        | _ => false
      unless unmade do reject sc why
  /-- The type of the argument `e` where a `p` is expected: braces make a value of the type that they are a call of. -/
  madeTy? (p : Ty) (e : Expr) : M (Option Ty) := do
    if let .call "$braced" [.call x _] := e then
      if ((← get).structs.lookup (heldStruct x)).isSome then return some (.struct x)
    givenTy sc p e

end MojoGrimoire.Comptime
