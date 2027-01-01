import MojoGrimoire.Comptime.Hidden
import MojoGrimoire.Comptime.GivenTraits
import MojoGrimoire.Comptime.LiteralParams
import MojoGrimoire.Comptime.Match

/-!
Function types as traits (#937): `def(Int) -> Int` bounds a type parameter by
the types whose values a call takes so.

A closure, a plain function and a struct that declares such a trait meet it
when they take as many parameters of the same types, and give a result of the
same type. They may leave out `raises`, and a parameter that is only read
fits one that is passed in another way
(`tests/sweep/closures-types/README.md`, point 9).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text of the function type `s`, which is not `thin`, as one that is. -/
def thinText (s : String) : String :=
  let step := fun ((d, done, out) : Nat × Bool × List Char) (c : Char) =>
    if done then (d, done, c :: out)
    else if c == '(' then (d + 1, false, c :: out)
    else if c == ')' && d == 1 then (0, true, "niht ".toList ++ c :: out)
    else if c == ')' then (d - 1, false, c :: out)
    else (d, false, c :: out)
  String.ofList (s.toList.foldl step (0, false, [])).2.2.reverse

/-- The function type whose trait has the name `k`. -/
def traitType? (k : Name) : Option Ty := do
  guard (isFunctionTrait k)
  let toks ← (lex (thinText k)).toOption
  let (t, _) ← ((annotation (10 * toks.length + 100)).run (textState k toks)).toOption
  match t with
  | .fn .. => some (Ty.substStructs [("Never", neverType)] t)
  | _ => none

/-- The name in such a trait of the parameter `p`, the one at `i` of the function type. -/
def traitParam (i : Nat) (p : Formal) : Name :=
  let x := if p.name == "" then s!"a{i}" else bareName p.name
  match p.kind with
  | .variadic => packName x
  | .keywords => keywordsMark ++ x
  | _ => x

/-- The trait of what a call takes as the function type `t` says. -/
def traitOf (t : Ty) : StructDecl :=
  let k := functionTrait t
  let methods : List FunDecl := match t with
    | .fn ps r _ =>
      let params := ps.toList.zipIdx.map fun ((x, c, t), i) => (⟨c, traitParam i (typeFormal x), t⟩ : Param)
      -- A result that is a reference points into the parameters with these names (#934).
      let places := referenceResult? r
      [{ name := "__call__", params := ⟨.read, "self", .struct k⟩ :: params, result := (places.map (·.2)).getD r, body := [.pass]
         origin := places.map (·.1), raises := .ofFnTy t }]
    | _ => []
  { name := k, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none
    methods, conformances := ["Movable", "Deinitable"], trait := true, required := ["__call__"] }

/-- The markers of the parameters of `traitOf` for the function type `t`, whose
first parameter is `self`. A call has the default values already
(`ownArgs`). -/
def traitMarkers (t : Ty) : Markers :=
  match t with
  | .fn ps .. =>
    let slash := (ps.formals.takeWhile (·.kind == .positional)).length
    { slash := if slash == 0 then none else some (slash + 1)
      star := match ps.formals.findIdx? (·.kind == .variadic) with
        | some i => some (i + 2)
        | none => (ps.formals.findIdx? (·.kind == .keyword)).map (· + 1) }
  | _ => {}

/-- Whether a value of the function type `have_` can be called as `want`
says. The convention of `*xs` is the same in both (#1917). -/
def fits (want have_ : Ty) : Bool :=
  match want, have_ with
  | .fn ps r effect, .fn qs r' effect' =>
    let (raised, raised') := (ps.raised, qs.raised)
    let ps := ps.toList
    let qs := qs.toList
    let conv (want have_ : Conv) : Bool :=
      want == have_ || have_ == .read
    let result (ps : List (Option Name × Conv × Ty)) (r : Ty) := resultByPosition (ps.map fun (x, _) => bareName (typeFormal x).name) r
    ps.length == qs.length && resultConverts (result qs r') (result ps r) &&
      rootsConvert (qs.map (·.2.1)) (ps.map (·.2.1)) (result qs r') (result ps r) &&
      (effect == effect' && raised == raised' || (effect == .mayRaise && effect' == .plain)) &&
      (ps.zip qs).all fun ((x, c, t), (y, c', t')) => keywordsAgree x y && t == t' && conv c c' &&
        (c == c' || (typeFormal x).kind != .variadic)
  | _, _ => false

/-- The parameters of the method `__call__` of the struct `s`, with how a call
sees each, but for `self` and those for the variables that a closure refers
to. -/
def callParams (st : State) (s : Name) : List (Param × Formal) :=
  match (findStruct st.out s).bind (·.methods.find? (·.name == "__call__")) with
  | none => []
  | some fd =>
    let key := s ++ ".__call__"
    let hidden := ((st.closures.lookup s).map (·.length)).getD ((st.passes.lookup key).getD []).length
    let seen := formals ((st.out.markers.lookup key).getD {}) ((st.out.defaults.lookup key).getD []) fd.params
    let all := (fd.params.filter (·.conv != .out)).zip seen
    (all.drop 1).take (all.length - 1 - hidden)

/-- The function types that say how a value of the type `t` can be called:
those of the traits that a struct declares, and that of a closure. -/
def callTypes (st : State) (t : Ty) : List Ty :=
  match t with
  | .fn .. => [t]
  | .struct s =>
    match findStruct st.out s with
    | none => []
    | some sd =>
      match st.closures.lookup s, sd.methods.find? (·.name == "__call__") with
      | some _, some fd =>
        [fd.raises.fnTy (.ofList ((callParams st s).map fun (p, f) => (f.encode, p.conv, p.ty))) (fd.origin.elim fd.result (referenceResult · fd.result))]
      | _, _ => (boundNames st.out (st.out.structs.length + 1) sd.conformances).filterMap traitType?
  | _ => []

/-- Whether the type `t` conforms to the trait `k`, a function type too. A type of the library
in a function type may be written as its application or as the struct that this names. -/
def meets (st : State) (t : Ty) (k : Name) : Bool :=
  match traitType? k with
  | some want =>
    let named (t : Ty) := Ty.withTuples st.source (Ty.bindBuiltin st.source t)
    (callTypes st t).any fun u => fits want u || fits (named want) (named u)
  | none => match t with
    -- A tuple or an optional value is written as such a type too, and has the traits of what it holds.
    | .fn _ r _ =>
      let held := (st.withLibrary t).2 matches .struct _
      meetsBound st.out t k st.withLibrary || (!held && ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable",
        "RegisterPassable"].contains k) || ((appliedGeneric? r).isNone && k == "TrivialRegisterPassable")
    -- A type that no declaration makes can be copied, moved and destroyed, and nothing more.
    | _ => st.meetsHere t k || isFunctionType t && ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "AnyType"].contains k

/-- The function type whose trait bounds the parameter in brackets `p`. -/
def calledAs? (p : CtParam) : Option Ty := p.bounds.findSome? traitType?

/-- What a parameter in brackets that the function type `want` bounds stands for when
it is given `m`: the type of a function takes the names, the markers and the
default values of `want`, but its own name of `**k`, and the errors of `want`, which the function may
never raise. One that a variable has `held` keeps its own. A `var` parameter takes its argument as
the function itself does (`directMark`). Its result is a reference only where that of `want` is (#934). -/
def asBound (want : Ty) (m : Meaning) (held : Bool := false) : Meaning :=
  match m, want with
  | .type (.fn qs r effect), .fn ps r' effect' =>
    let named := FnParams.ofList ((ps.toList.zip qs.toList).map fun ((x, _, _), (y, c, t)) =>
      (if (typeFormal y).kind == .keywords then y else if !held && c == .owned then
        some (x.getD "/ " ++ directMark) else x, c, t))
    let (raised, effect) := if !held && effect' == .mayRaise then (ps.raised, effect') else (qs.raised, effect)
    let result := match referenceResult? r, referenceResult? r' with
      | some (_, t), some (os, _) => referenceResult os t
      | some (_, t), none => t
      | none, _ => r
    .type (.fn (raised.elim named (named.raising ·)) result effect)
  | _, _ => m

/-- The start of the name under which a scope holds the function type that the
values of a struct are called as (`calledNames`). -/
def calledPrefix : String := "$called "

/-- The name under which a scope holds the function type of the parameter in brackets `x`. -/
def calledBy (x : Name) : Name := calledPrefix ++ "by " ++ x

/-- What a scope holds of the parameter in brackets `x`, whose values are of the struct `s` and are
called as the function type `t` says. Two parameters may stand for one struct. -/
def calledEntries (x s : Name) (t : Ty) : List (Name × Meaning) :=
  [(calledPrefix ++ s, .type t), (calledBy x, .type t)]

/-- For each parameter in brackets of `sig` that a function type bounds and
that is a struct among `params`: that type (`calledEntries`). -/
def calledNames (sig : CtSig) (params : List (Name × Meaning)) : List (Name × Meaning) :=
  sig.params.flatMap fun p => match params.lookup p.name, calledAs? p with
    | some (.type (.struct s)), some t => calledEntries p.name s t
    | _, _ => []

/-- The declarations among `ds` of the variables that `uses` names, and of those that these use, as a text:
what tells variables of one name apart, since each has its type from it. -/
def declarationsOf (uses : Name → Bool) : List (Name × Ty × Option Expr) → String
  | [] => ""
  | (x, t, e) :: ds =>
    if !uses x then declarationsOf uses ds else
    let text := Print.tyText t
    s!" {x}: {text} = {(e.map (Print.exprText 0)).getD ""}" ++
      declarationsOf (fun y => uses y && y != x || mentions y text || e.any (Expr.names y)) ds

/-- The key of a call of the value of `e`, as the source writes it, in the body being read. -/
def calledKey (st : State) (sc : Scope) (e : Expr) : String :=
  s!"{st.current} {Print.exprText 0 e}{declarationsOf (Expr.names · e) sc.declared}$called"

/-- Notes, in the pass that checks every declaration, for which parameter in brackets the type of
the value of `e` stands, which the program calls: in a copy of the body two of these may be one struct. -/
def noteCalled (sc : Scope) (e : Expr) (type : M (Option Ty)) : M Unit := do
  let st ← get
  if !st.checking || !(st.opens || sc.names.any (·.1.startsWith calledPrefix)) then return
  let some (.struct s) ← type | return
  if !isArchetype st.out s then return
  let stands : Name × Meaning → Bool
    | (x, .type (.struct a)) => a == s && s.startsWith s!"_{x}_"
    | _ => false
  -- A parameter of the struct around a method has only the name `Self.F`.
  let around := match sc.names.lookup "Self" with
    | some (.type (.struct x)) => ((st.structs.lookup x).map (·.2)).getD []
    | _ => []
  if let some (x, _) := (sc.names ++ around).find? stands then
    modify fun st => { st with viaTrait := (calledKey st sc e, x) :: st.viaTrait }

/-- The function type that the call of the value of `e`, of the struct `s`, follows in the scope
`sc`: that of the parameter in brackets for which its type stands (`noteCalled`). -/
def calledAt? (sc : Scope) (e : Expr) (s : Name) : M (Option Ty) := do
  let some (.type t) := sc.names.lookup (calledPrefix ++ s) | return none
  let st ← get
  let key := calledKey st sc e
  let [x] := (st.viaTrait.filterMap fun (k, x) => if k == key then some x else none).eraseDups | return some t
  match sc.names.lookup x, sc.names.lookup (calledBy x) with
  | some (.type (.struct u)), some (.type v) => pure (some (if u == s then v else t))
  | none, some (.type v) => pure (some v)
  | _, _ => pure (some t)

/-- The names in scope at the top of the body of `fd`: its arguments, then
`names`. The receiver of a closure has no name there, since `self` is that of
the method around it. -/
def bodyNames (fd : FunDecl) (names : List (Name × Meaning)) : List (Name × Meaning) :=
  let closure := fd.name.startsWith "__call__" && (names.lookup "self").isSome
  (fd.params.filter fun p => !(closure && p.name == "self")).map (fun p => (bareName p.name, (literalNamed? p names).getD .dynamic)) ++ names

/-- Whether a function type bounds the type of some value in the scope `sc`. -/
def Scope.callsByBound (sc : Scope) : Bool := sc.names.any (·.1.startsWith calledPrefix)

/-- The arguments `args` of a call, each with the place of its parameter among `own` and whether it was given by
name, as the text of a call: by position while that reaches the parameter, and then by name. -/
def filledArgs? (own : List Formal) (args : List (Nat × Expr × Bool)) : Option (List Expr) := do
  let mut out : List Expr := []
  let mut named := false
  for (j, e, byName) in args do
    let f ← own[j]?
    if f.kind != .keyword && (!byName && !named || f.kind == .positional) then
      if named || out.length != j then none
      out := out ++ [e]
    else
      named := true
      out := out ++ [keywordArg f.name e]
  some out

/-- The arguments `args` of a call of the value of `c`, whose type `type` finds. Where it stands
for a parameter that a function type bounds, they follow the names and the
default values of that type, and here they become arguments for the
parameters of the value's own `__call__`. -/
def ownArgs (sc : Scope) (c : Expr) (type : M (Option Ty)) (args : List Expr) : M (List Expr) := do
  if !sc.callsByBound then return args
  let some (.struct s) ← type | return args
  let some (.fn ps ..) ← calledAt? sc c s | return args
  let own := (callParams (← get) s).map (·.2)
  let (names, values) := (args.map splitKeyword).unzip
  let taken ← match bindArgs ps.formals names with
    | .ok taken => pure taken
    | .error (.unexpected x) => reject sc (.unexpectedKeyword x)
    | .error _ => return args
  if own.length != taken.length then return args
  let written := values.zipIdx.map fun (e, i) => (taken.idxOf (some i), e, (names[i]?).join.isSome)
  let left := (ps.formals.zip taken).zipIdx.filterMap fun ((f, i), j) =>
    if i.isSome then none else f.default.map (j, ·, true)
  if written.any (·.1 >= own.length) then return args
  match filledArgs? own (written ++ left) with
  | some args => pure args
  | none => outside "arguments by name, out of order, for parameters that take none"

/-- The arguments `values` of a call for the parameters `own` of the function that runs, where `taken` says which
one fills each and `names` which were given by name. `defaults` fill the others. They run in the order in which the call writes them. -/
def writtenArgs? (own : List Formal) (taken : List (Option Nat)) (names : List (Option Name)) (values : List Expr)
    (defaults : List (Option Expr)) : Option (List Expr) := do
  let written := values.zipIdx.map fun (e, i) => (taken.idxOf (some i), e, (names[i]?).join.isSome)
  let left := (taken.zip defaults).zipIdx.filterMap fun ((i, e), j) => if i.isSome then none else e.map (j, ·, true)
  let inOrder := (taken.zip defaults).zipIdx.filterMap fun ((i, e), j) => ((i.bind (values[·]?)) <|> e).map (j, ·, false)
  let isPlain : Expr → Bool
    | .int _ | .num _ | .bool _ | .str _ | .place (.var _) => true
    | _ => false
  let filled := taken.filterMap id
  if (filled.zip (filled.drop 1)).all (fun (i, j) => i < j) then filledArgs? own inOrder <|> filledArgs? own (written ++ left) else
  filledArgs? own (written ++ left) <|> if values.all isPlain then filledArgs? own inOrder else none

/-- The arguments `args` of a call that follows the parameters `want` of a function type, for a
function with the parameters `own`: a default value of the type stands where the call gives none.
Gives none when they do not fit. -/
def argumentsFor? (want own : List Formal) (args : List Expr) : M (Option (List Expr)) := do
  let (names, values) := (args.map splitKeyword).unzip
  if want.any (·.takesMany) then return some args
  let .ok taken := bindArgs want names | return none
  if own.length != taken.length then return none
  match writtenArgs? own taken names values (want.map (·.default)) with
  | some args => pure (some args)
  | none => outside "arguments by name, out of order, for parameters that take none"

/-- The arguments `args` of a call of the function `g` of `prog`, a constant of the function type `t`, for
the parameters of `g`: the names and the default values are those of `t`. -/
def typedArgs (sc : Scope) (prog : Program) (g : Name) (t : Ty) (args : List Expr) : M (List Expr) := do
  let (.fn ps .., some fd) := (t, findFun prog g) | return args
  let own := (formalParams prog g fd.params).map (·.2)
  let names := args.map (splitKeyword · |>.1)
  if args.length == own.length && names.all (·.isNone) then return args
  if let .error (.unexpected x) := bindArgs ps.formals names then reject sc (.unexpectedKeyword x)
  pure ((← argumentsFor? ps.formals own args).getD args)

end MojoGrimoire.Comptime
