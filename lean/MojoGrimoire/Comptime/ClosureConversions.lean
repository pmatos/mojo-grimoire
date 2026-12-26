import MojoGrimoire.Comptime.AddedInits
import MojoGrimoire.Comptime.Hidden

/-!
The conversion of a closure that refers to variables by an `@implicit` initializer with parameters
in brackets (#1917).

Such an initializer takes the variables beside the closure (`MojoGrimoire.Comptime.withHidden`), and
they are known only where the closure is written, not where inference finds a conversion
(`MojoGrimoire.Comptime.settleConversions`). So the construction is written there: `g(c)` for
`def g(s: S)` is `g(S(c))`, and so are a declaration, an assignment and a `return`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the struct `sd` of the program `source` has an `@implicit` initializer with parameters
in brackets. -/
def convertsOpenly (source : Program) (sd : StructDecl) : Bool :=
  (initSignatures source sd).zipIdx.any fun ((_, sig), i) => sig != {} && sd.implicitInits.contains i

/-- The expression `e` where the type `t` is expected: its construction, when `e` names a closure that
refers to variables and `t` a struct that converts it. So is each element of a list literal, and each
arm of a conditional expression. A `lambda` that is itself an argument of a call (`isArgument`) converts to none. -/
def closureAs (r : Reader) (sc : Scope) (t : Ty) (e : Expr) (isArgument : Bool := false) : M Expr := do
  match t, e with
  | .list u, .list .unknown es | .array u _, .list .unknown es => .list .unknown <$> es.mapM (arms u)
  | _, _ => arms t e
where
  /-- One value `e` where the type `t` is expected, or each arm of it. -/
  arms (t : Ty) (e : Expr) : M Expr := do
    match e with
    | .call f [c, x, y] => do
      if f != condCall then return e
      -- Two closures have no type in common, whatever is expected.
      let (u, v) := (← typeOf sc x, ← typeOf sc y)
      if u != v && (← holdsClosure u) && (← holdsClosure v) then return e
      pure (.call f [c, ← one t x, ← one t y])
    | e => one t e
  /-- Whether `t` is the type of a closure. -/
  holdsClosure (t : Option Ty) : M Bool := do
    let some (.struct c) := t | pure false
    pure ((← get).closures.lookup c).isSome
  /-- One value `e` where the type `t` is expected. -/
  one (t : Ty) (e : Expr) : M Expr := do
    let .struct s := t | return e
    let st ← get
    let some sd := findStruct st.source s | return e
    if !convertsOpenly st.source sd || (st.source.generics.lookup s).isSome then return e
    let misfit : M Expr := erroneous sc (.typeMismatch t .unknown)
    if e.lambda?.isSome then return ← if isArgument then misfit else pure e
    unless e matches .place _ | .transfer _ do return e
    let some (.struct c) ← typeOf sc e | return e
    unless (st.closures.lookup c).any (!·.isEmpty) do return e
    -- No initializer that takes the closure is a wrong type here, not a wrong construction.
    match (r.expr sc (.call s [e])).run st with
    | .error (.rejected _) => misfit
    | .error why => throw why
    | .ok (.call f _, _) => if isNoMatchName (calleeName f) || f.startsWith "$error" then misfit else pure (.call s [e])
    | .ok _ => pure (.call s [e])

/-- Whether one of the values `es` may need `closureAs`: it is a `lambda`, or the program has a closure that
refers to variables. -/
def mayHoldClosure (es : List Expr) : M Bool := do
  pure ((← get).closures.any (!·.2.isEmpty) || es.any fun
    | .list _ xs => xs.any (·.lambda?.isSome)
    | e => (splitKeyword e).2.lambda?.isSome)

/-- The arguments `args` of a call of a declaration with the parameters `ps`, each where the type of
its parameter is expected. -/
def closureArgs (r : Reader) (sc : Scope) (ps : List Param) (args : List Expr) : M (List Expr) :=
  args.zipIdx.mapM fun (a, i) => do
    match splitKeyword a with
    | (none, e) => (ps[i]?).elim (pure e) fun p => closureAs r sc p.ty e true
    | (some x, e) => match ps.find? (·.name == x) with
      | some p => keywordArg x <$> closureAs r sc p.ty e true
      | none => pure a

/-- The call `e` with its arguments where types are expected (`closureAs`), when the program has one
declaration of the name that it calls. -/
def closureCall (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  let st ← get
  unless ← mayHoldClosure (match e with
    | .call _ args | .method _ _ args => args
    | _ => []) do return e
  match e with
  | .call f args =>
    match st.source.funs.filter (·.name == f), findStruct st.source f with
    | [fd], none => .call f <$> closureArgs r sc fd.params args
    | [], some sd => match writtenInits sd with
      | [fd] => .call f <$> closureArgs r sc (fd.params.drop 1) args
      | _ => pure e
    | _, _ => pure e
  | .method p m args =>
    let named := match p with
      | .var x => if (sc.names.lookup x).isNone then findStruct st.source x else none
      | _ => none
    let owner ← match named with
      | some sd => pure (some sd)
      | none => match ← typeOf sc (.place p) with
        | some (.struct x) => pure (findStruct st.source ((st.structs.lookup x).elim x (·.1)))
        | _ => pure none
    let some sd := owner | return e
    let [(fd, i)] := sd.methods.zipIdx.filter (·.1.name == m) | return e
    .method p m <$> closureArgs r sc (if sd.staticAt i then fd.params else fd.params.drop 1) args
  | e => pure e

/-- The statement `s`, whose value stands where a type is expected (`closureAs`). -/
def closureStmt (r : Reader) (sc : Scope) (s : Stmt) : M Stmt := do
  unless ← mayHoldClosure (match s with
    | .decl _ _ (some e) | .assign _ e | .ret (some e) => [e]
    | _ => []) do return s
  match s with
  | .decl x t (some e) => pure (.decl x t (some (← closureAs r sc t e)))
  | .assign p e => match ← typeOf sc (.place p) with
    | some t => pure (.assign p (← closureAs r sc t e))
    | none => pure s
  | .ret (some e) => pure (.ret (some (← closureAs r sc sc.within.result e)))
  | s => pure s

end MojoGrimoire.Comptime
