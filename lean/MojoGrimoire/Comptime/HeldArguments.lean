import MojoGrimoire.Comptime.ReferredElements

/-!
Members that a trait fixes in the arguments of a call, in generic code (#2057).

With `comptime E = Int` in a trait, a `List[Int]` is no `List[T.E]`. So neither
is passed for the other, and no list literal is a `List[T.E]`. An initializer
that `@fieldwise_init` makes takes no literal for a field of the type `T.E`, as
a variable of that type takes none; a function and a written initializer do
(`tests/sweep/associated-types/README.md`, point 9).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type `t` of a parameter of a declaration, or of what it holds, where `named` tells the name
that a call gives each of its parameters in brackets, or none where one of the
others, `undecided`, is in it. -/
def passedType (undecided : List Name) (named : List (Name × Name)) : Ty → Option Ty
  | .struct s => one (.struct s)
  | .list t => .list <$> one t
  | .fn ps g e => do
    let ps ← ps.toList.mapM fun (x, c, t) => return (x, c, ← one t)
    pure (.fn (.ofList ps) g e)
  | t => some t
where
  /-- The same for a type that holds no other. -/
  one : Ty → Option Ty
    | .struct s => do
      let parts := s.splitOn "."
      let x :: rest := if parts.head? == some "Self" && parts.length > 1 then parts.drop 1 else parts | none
      match named.lookup x with
      | some y => pure (.struct (".".intercalate (y :: rest)))
      | none => if undecided.contains x then none else pure (.struct s)
    | t => some t

/-- The name in the scope `sc` of the type parameter that the program calls `a`. -/
def parameterName? (sc : Scope) (a : Name) : Option Name :=
  (sc.names.find? fun (_, m) => match m with
    | .type u => u == .struct a
    | _ => false).map (·.1)

/-- The parameters in brackets of a declaration with the parameters `ps` and
the names that a call gives them: in the brackets `brackets`, or, for one that
is the whole type of an argument, by the type parameter that this argument has as its type. -/
def namesGiven (sc : Scope) (ps : List CtParam) (brackets : List BracketArg) (args : List (Ty × Expr)) :
    M (List (Name × Name)) := do
  let written := (ps.zip brackets).filterMap fun (p, x, e) => match x, e with
    | none, .place q => some (p.name, (parameterName? sc (Print.placeText q)).getD (Print.placeText q))
    | _, _ => none
  let inferred ← args.filterMapM fun (t, e) => do
    let .struct s := t | return none
    let some x := sourceOf e | return none
    let some (.struct a) ← typeOf sc (.place (.var x)) | return none
    if !isArchetype (← get).out a then return none
    return (parameterName? sc a).map ((s.splitOn ".").getLast?.getD s, ·)
  pure (written ++ inferred)

/-- What the argument `e` tells of its type: whether it holds a member that a
trait fixes, or nothing. A literal of a list holds none. -/
def holdsHere (r : Reader) (sc : Scope) (e : Expr) : M (Option Bool) := do
  match sourceOf e, e with
  | some x, _ =>
    let u := (seenAs sc x).1
    if u matches .list _ | .fn .. then some <$> holdsFixed r sc u else pure none
  | none, .list .. => pure (some false)
  | none, .call g _ =>
    let st ← get
    if (signature? st.source g).isSome then return none
    let some fd := st.source.funs.find? (·.name == g) | return none
    if fd.result matches .list _ | .fn .. then some <$> holdsFixed r sc fd.result else pure none
  | _, _ => pure none

/-- Whether `holdsHere` can tell anything of the argument `e` of a call. -/
def mayHold (sc : Scope) (e : Expr) : Bool :=
  let e := (splitKeyword e).2
  match sourceOf e, e with
  | some x, _ => ((seenAs sc x).1 matches .list _ | .fn ..)
  | none, .list .. | none, .call .. => true
  | _, _ => false

/-- Whether an argument of the types `args` is refused: its type or that of
the parameter holds a member that a trait fixes, and the other does not. -/
def refused? (r : Reader) (sc : Scope) (undecided : List Name) (named : List (Name × Name)) (args : List (Ty × Expr)) :
    M (Option CheckError) :=
  args.findSomeM? fun (t, e) => do
    if t matches .num _ | .bool then return (← holdsHere r sc e).map fun _ => .typeMismatch t .unknown
    unless t matches .list _ | .fn .. do return none
    let some t := passedType undecided named t | return none
    let some held ← holdsHere r sc e | return none
    let wanted ← holdsFixed r sc t
    -- A literal is of the type that its place asks for.
    if wanted == held || (!wanted && (e matches .list ..)) then return none
    pure (some (.typeMismatch t .unknown))

/-- Rejects the call with the arguments `args` of one of the functions with the
parameters `sigs`, each with its key and its own parameters in brackets, where
`refused?` refuses an argument in every one that takes so many: `several` is the
error where there are several. -/
def refuseCall (r : Reader) (sc : Scope) (several : CheckError) (sigs : List (Name × List Param)) (outer : List CtParam)
    (brackets : List BracketArg) (args : List Expr) : M Unit := do
  let source := (← get).source
  let errors ← sigs.filterMapM fun (key, ps) => do
    let own := (signature? source key).elim [] (·.params)
    let .ok taken := filledBy source key (ps.filter (·.name != "self")) args | return none
    let names ← namesGiven sc own brackets taken
    let undecided := (own ++ outer).map (·.name)
    pure (some (← refused? r sc undecided names taken))
  match errors with
  | [some e] => if sigs.length == 1 then reject sc e else reject sc several
  | [] => pure ()
  | es => if es.all (·.isSome) then reject sc several

/-- Rejects a call of the initializer that `@fieldwise_init` gives the struct
`sd`, its only one that takes the arguments `args`, with a literal for a member
that a trait fixes. -/
def refuseFields (r : Reader) (sc : Scope) (sd : StructDecl) (brackets : List BracketArg) (args : List Expr) : M Unit := do
  let source := (← get).source
  let fits := (initParams sd).filterMap fun (key, ps) => ((filledBy source key ps args).toOption).map (key, ·)
  let [("", taken)] := fits | return
  let ps := (signature? source sd.name).elim [] (·.params)
  let names ← namesGiven sc ps brackets taken
  for (t, e) in taken do
    if let some t@(.struct _) := passedType (ps.map (·.name)) names t then
      caught (refuseFixed r sc t e) fun err =>
        reject sc (if err matches .typeMismatch .. then .noMatchingInit (.struct sd.name) else err)

/-- What the expression `e` calls: the value whose method it is, if any, the name,
the brackets after it and the arguments. -/
def callParts : Expr → Option (Option Place × Name × List BracketArg × List Expr)
  | .call f args => some (none, f, [], args)
  | .callValue _ (.place (.index (.field p m) i)) args => some (some p, m, indexArgs i, args)
  | .callValue _ (.place (.index (.var f) i)) args => some (none, f, indexArgs i, args)
  | .method p m args => some (some p, m, [], args)
  | _ => none

/-- Rejects the expression `e` for what it does with values of a member that a trait
fixes, as an operator (`refuseOperands`) or as a call. -/
def refuseUses (r : Reader) (sc : Scope) (e : Expr) : M Unit := do
  let st ← get
  unless st.checking do return
  refuseOperands r sc e
  match e with
  | .call f args => (packedArgs st.source (sc.real f) args).forM (refuseMade sc)
  | .method _ "format" args => args.forM (refuseMade sc)
  | _ => pure ()
  if sc.names.all fun (_, m) => !(m matches .type (.struct _)) then return
  let some (p, f, written, args) := callParts e | return
  if args.isEmpty then return
  let (f, brackets) := (bracketed? (.var f)).getD (f, written)
  match p with
  | none =>
    if let some sd ← sourceStruct? f then return ← refuseFields r sc sd brackets args
    unless args.any (mayHold sc) do return
    let funs := st.source.funs.filter (·.name == sc.real f)
    refuseCall r sc (.noMatchingInit (.struct f)) (funs.zipIdx.map fun (fd, i) => (signatureKey none fd.name i, fd.params)) [] brackets args
  | some p =>
    -- The type of `p` takes long to find.
    unless args.any (mayHold sc) do return
    let some (.struct x) ← typeOf sc (.place p) | return
    let some sd ← sourceStruct? ((st.structs.lookup x).elim x (·.1)) | return
    let ms := sd.methods.zipIdx.filter (·.1.name == f)
    let outer := (signature? st.source sd.name).elim [] (·.params)
    refuseCall r sc (.noMatchingMethod f) (ms.map fun (fd, k) => (methodKey sd k, fd.params)) outer brackets args

end MojoGrimoire.Comptime
