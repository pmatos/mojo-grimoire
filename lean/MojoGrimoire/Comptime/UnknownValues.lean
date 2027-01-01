import MojoGrimoire.Comptime.Names
import MojoGrimoire.Parse.Callees

/-!
The value of an expression in code whose parameters have no values yet: only its normal form
is known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `e`, which inference makes of an integer literal, still holds an integer. -/
def holdsWhole : Expr → Bool
  | .int _ | .num (.int _) => true
  | .call _ [e] | .list _ [e] => holdsWhole e
  | _ => false

/-- The callee that marks a float made of an integer literal. -/
def wholeFloat : Name := "$wholeFloat"

/-- The argument that a program writes as `e`, and of which inference makes `e'`, as a normal form tells it: an
integer literal that becomes a float is another value than a float literal, `V(2)` than `V(2.0)`. -/
def literalPart (st : State) (e e' : Expr) : Expr :=
  match norm st.table false e with
  | .int none _ => if holdsWhole e' then e' else .call wholeFloat [e']
  | .float x => .num (.literal x)
  | _ => e'

/-- Whether `e`, which inference makes of an expression, is a value that needs nothing of the program: a literal, a
bound such as `Int.MAX`, what an operator makes of these, or an optional value that holds one or none. -/
def writtenValue : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .list _ [] => true
  | .unary _ e | .list _ [e] => writtenValue e
  | .call f [e] => isOptionalName f && writtenValue e
  | .binary _ a b => writtenValue a && writtenValue b
  | _ => false

/-- The initializer or the fields that `ps` stand for, with the types that these name in the scope `sc`. A type
that a value in brackets makes stays as it is written: that value may be the one that is read. -/
def readTypes (r : Reader) (sc : Scope) (ps : List Param) : M (List Param) :=
  ps.mapM fun p => do
    if (Print.tyText p.ty).contains '(' then return p
    match (r.ty sc p.ty).run (← get) with
    | .ok (t, st) => set st; return { p with ty := t }
    | .error _ => return p

/-- The struct `sd` with the initializers that the program writes for it, whatever is declared of it so far, and the
key of each. One that has parameters in brackets of its own leaves it as it is. -/
def withSourceInits (r : Reader) (sd : StructDecl) : M (StructDecl × List (Name × Name)) := do
  let st ← get
  let (s, names) := (st.structs.lookup sd.name).getD (sd.name, [])
  let some src := st.source.structs.find? (·.name == s) | return (sd, [])
  let inits := src.earlierInits ++ src.init.toList
  let key (x : Name) (i : Nat) := overloadName (x ++ ".__init__") i
  let keys := (List.range (max 1 inits.length)).map fun i => (key s i, key sd.name i)
  if (List.range inits.length).any fun i => (signature? st.source (signatureKey (some s) "__init__" i)).any (!·.params.isEmpty) then
    return (sd, keys)
  let sc : Scope := { names := ("Self", .type (.struct sd.name)) :: names, within := declScope sd.name, static := true }
  let inits ← inits.mapM fun fd => do pure { fd with params := ← readTypes r sc fd.params, body := [] }
  let fields ← if !sd.fields.isEmpty || !src.fieldwiseInit then pure sd.fields else do
    pure ((← readTypes r sc (src.fields.map fun (f, t) => ⟨.read, f, t⟩)).map fun p => (p.name, p.ty))
  return ({ sd with fields, replacedInits := inits.dropLast, init := inits.getLast? }, keys)

/-- The callees `fs`, and those in the default values of the initializers of the structs among them, `n` deep. -/
def withDefaultCallees (st : State) : Nat → List Name → List Name
  | 0, fs => fs
  | n + 1, fs =>
    let written := fs.map fun f => ((st.structs.lookup f).map (·.1)).getD f
    let named := st.source.defaults.filter fun (k, _) => written.any fun s => k == s ++ ".__init__" || k.startsWith (s ++ ".__init__$")
    withDefaultCallees st n (fs ++ named.flatMap fun (_, ds) => ds.flatMap fun (_, d) => Expr.callNames d).eraseDups

/-- The program in which the initializers that the calls in `e` may choose are declared, with their default values:
the values in brackets of a declaration are read before the declarations of the program are complete. -/
def withInitsOf (r : Reader) (e : Expr) : M Program := do
  let mut structs := []
  let mut defaults := []
  let mut markers := []
  let source := (← get).source
  for f in withDefaultCallees (← get) 3 (Expr.callNames e) do
    let some sd := findStruct (← get).out f | continue
    let (sd, keys) ← withSourceInits r sd
    structs := sd :: structs
    for (k, own) in keys do
      defaults := defaults ++ ((source.defaults.lookup k).map (own, ·)).toList
      markers := markers ++ ((source.markers.lookup k).map (own, ·)).toList
  let out := (← get).out
  return { out with
    structs := out.structs.map fun sd => (structs.find? (·.name == sd.name)).getD sd
    defaults := defaults ++ out.defaults, markers := out.markers ++ markers }

/-- Whether the default value `d` runs a function of the program: it is then a value of its own, which equals
none that is written. -/
def runsFunction (source : Program) (d : Expr) : Bool :=
  (Expr.callNames d).any fun f =>
    let f := (f.takeWhile (· != '[')).toString
    f.contains '.' || source.funs.any (·.name == f)

/-- The default values of the initializers in `prog` that the calls in `e` may choose, each by the callee and the
parameter: as the program writes it, and what inference makes of its value. -/
def initDefaults (r : Reader) (prog : Program) (e : Expr) : M (List ((Name × Name) × Expr × Expr)) := do
  let mut found := []
  for f in (Expr.callNames e).eraseDups do
    let some sd := findStruct prog f | continue
    let st ← get
    let names := ((st.structs.lookup sd.name).map (·.2)).getD []
    for (c, i) in (initCallees prog sd).zipIdx do
      let sc : Scope := { names, within := declScope (overloadName (sd.name ++ ".__init__") i), static := true }
      for (prm, p) in c.params do
        let some d := p.default | continue
        let opaque_ := Expr.call s!"$default {c.cand.name} {p.name}" []
        let read : M Expr := do
          if runsFunction st.source d then return opaque_
          let known := norm st.table false d matches .int none _ | .float _
          -- `Optional[Int]()` is another value than `None`.
          if !known && !(d matches .list _ []) then if let some (_, v) ← typeWhere prog sc.within id prm.ty d then if writtenValue v then return v
          let value ← if known || (Expr.callNames d).any (findStruct prog · |>.isSome) then pure d else
            match ← r.meaning sc prm.ty d with
            | .value v _ => pure v
            | _ => pure opaque_
          -- A value that was just read is a function of the program from now on.
          let prog := { prog with funs := (← get).out.funs }
          return ((← typeWhere prog sc.within id prm.ty value).map (·.2)).getD opaque_
        -- An error of a default value is the one of its declaration.
        let made ← match read.run st with
          | .ok (v, st') => set { st' with extra := st.extra }; pure v
          | .error _ => pure opaque_
        found := found ++ [((c.cand.name, p.name), d, made)]
  return found

mutual
/-- The expression `e` in brackets as its normal form is made of it, where inference makes `e'` of it. A
call of an initializer stands there as the initializer that it chooses with all of its arguments, each in its
place and converted, so `V(1)` and `V(1, b=0)` are one value where `b` is 0 when it is left out (#2507):
`prog` declares these (`withInitsOf`), and `defaults` holds the default values (`initDefaults`). -/
def chosenCall (st : State) (prog : Program) (defaults : List ((Name × Name) × Expr × Expr)) : Expr → Expr → Expr
  -- The elements of `[1, 2.0]` tell which of them were integers.
  | .list _ es, e' => .call wholeFloat (e' :: es.map fun e => .bool (norm st.table false e matches .int none _))
  | .call f args, e' =>
    let given := chosenCalls st prog defaults args
    -- `Float64(2)` is what `2` becomes where a `Float64` is expected.
    if let (true, [part]) := ((keywordName? f).isSome || (NumTy.ofName? f).isSome || f == bracedCall, given) then part e' else
    let bound : Option Expr := do
      let .call g es := e' | none
      let sd ← findStruct prog (baseName g)
      let c ← (initCallees prog sd).find? (·.cand.name == g)
      let filled ← (bindArgs (c.params.map (·.2)) (args.map (splitKeyword · |>.1))).toOption
      guard (filled.length == es.length)
      let parts ← ((c.params.zip filled).zip es).mapM fun (((_, p), i), e') => match i with
        | some i => given[i]?.map (· e')
        | none => (defaults.lookup (g, p.name)).map fun (d, v) => literalPart st d v
      pure (.call g parts)
    bound.getD (literalPart st (.call f args) e')
  | e, e' => literalPart st e e'

/-- What `chosenCall` makes of what inference makes of each of the arguments `es`. -/
def chosenCalls (st : State) (prog : Program) (defaults : List ((Name × Name) × Expr × Expr)) : List Expr → List (Expr → Expr)
  | [] => []
  | e :: es => chosenCall st prog defaults e :: chosenCalls st prog defaults es
end

/-- The value of the expression `e` in the pass that checks every declaration,
which computes nothing: what its normal form tells of it. A statement of the
program checks the expression where it stands. -/
def unknownValue (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let st ← get
  let checks (t : Ty) : Stmt := if t == .unknown then .discard e else .decl s!"check__v{st.fresh}" t (some e)
  if let .call f [] := e then
    if let some _ := st.table f then
      if let some fd := findFun st.out f then
        if t == .unknown || t == fd.result then return .value e fd.result
  addExtra (checks t)
  modify fun st => { st with fresh := st.fresh + 1 }
  -- A value made of one that has an error has that error (#1595).
  if let some m := markIn? [e] then
    let why := match m with
      | .call m _ => (st.marks.lookup m).getD .failedEvaluation
      | _ => .failedEvaluation
    return .value (.call (← marked why) []) t
  match ← typeWhere st.out (declScope sc.within.name) id t e with
  | none => pure (.value (.call (← marked .failedEvaluation) []) t)
  | some (u, e') =>
    -- A function that is no value of the type leaves a call to another declaration of its name.
    if let (true, .funRef f, .fn ..) := (st.choosing, e', t) then
      let named := if isAmbiguousName f then markedBaseName f else baseName f
      if (valuesOf st.out named t).isEmpty then reject sc (.typeMismatch t .unknown)
    let u := settledTy u
    if takesReference u then return .value e u
    let made := !(e matches .call "$if" _) && runsMethod (findStruct st.out · |>.isSome) e
    let held ← if !made then pure e else do
      let prog ← withInitsOf r e
      let defaults ← initDefaults r prog e
      let e' := ((← typeWhere prog (declScope sc.within.name) id t e).map (·.2)).getD e'
      pure (chosenCall (← get) prog defaults e e')
    let n := match norm (← get).table false held, u with
      | .other k, .num (.int j) => .atom j k
      | n@(.other _), .struct _ | n@(.int ..), .struct _ => if u == indexTy then indexNorm n else .other n.key
      | n@(.int ..), .num _ | n@(.bool _), .bool | n@(.bool _), .num .bool => n
      | n, _ => .other n.key
    pure (.value (← symbolFor n u) u)

/-- The error of the member `k` of the type `m`, which the program names `h`, where a type stands and `k` is none: a
method of the struct is a value. -/
def lackedType (h k : Name) (m : Meaning) : M CheckError := do
  let isMethod ← match m with
    | .type (.struct x) => pure ((← sourceStruct? x).any (·.methods.any (·.name == k)))
    | _ => pure false
  pure (if isMethod then .valueAsType s!"{h}.{k}" else .unknownAttribute h k)

end MojoGrimoire.Comptime
