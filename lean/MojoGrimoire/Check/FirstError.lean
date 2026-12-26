import MojoGrimoire.Check.Need
import MojoGrimoire.Check.TypePhase

/-!
Which error of a program is the first (#1597).

A program shows the first of its errors in the order in which its
declarations are resolved. A declaration is resolved where something first
needs it (`Need`), and otherwise at its own turn (`MojoGrimoire.Check.Rounds`).
This module tells what is resolved of a declaration that is needed. A
declaration that needs itself is a cycle, reported where it is entered again.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- When a function of the program that only checks compile-time code has its
turn. Such code is checked once, by a function of its own that each use calls
and needs, body and all.

One of the file comes where it stands (`file`).
One of the struct or trait `s` comes after `before` of its members (`member`),
and a constant of the body at `who` that nothing uses comes after all bodies
of its kind (`unused`). `repeated` holds a name declared twice in the file, and
`twice` one that the trait `s`, or one of the struct `s`, has twice, at
least once for a constant;
`promised` what the traits of the struct `s` promise, and `used` has no turn. -/
inductive Turn where
  | repeated
  | twice (s : Name)
  | file
  | member (s : Name) (before : Nat)
  | unused (who : Name)
  | promised (s : Name)
  | used
  deriving BEq

/-- A declaration whose types and defaults may need compile-time code: a
free function by index; a method of a struct by index; an initializer of
one, the last 0 and those before it from 1; or the fields of a struct. -/
inductive Site where
  | func (i : Nat)
  | method (s : Name) (j : Nat)
  | init (s : Name) (k : Nat)
  | fields (s : Name)
  deriving BEq

/-- The part of a declaration that the default value of its parameter `x` is.
The type of `x` is the part `x`, and the result the part with no name. -/
def defaultPart (x : Name) : Name := x ++ "="

/-- The part of a struct that the conditions of its traits are, among its
`Site.fields`. -/
def traitsPart : Name := "$traits"

/-- The part that the `where` of the method `m` is, there too. -/
def wherePart (m : Name) : Name := "$where " ++ m

/-- The functions that check compile-time code, each with its turn, and those
that each part of a declaration needs. -/
structure Checks where
  turns : List (Name × Turn) := []
  needed : List ((Site × Name) × List Name) := []

/-- What has been resolved: the structs and traits whose traits are being
resolved, or, with `true`, are resolved; the structs whose contents are, or are
being, resolved; the free functions by index whose signature is being resolved, or,
with `true`, is resolved; the methods, each its struct and index, and those among them
whose signature is being resolved (`entered`); and the functions that
check compile-time code, with `true` when they are done. -/
structure Resolved where
  traits : List (Name × Bool) := []
  structs : List Name := []
  funs : List (Nat × Bool) := []
  methods : List (Name × Nat) := []
  entered : List (Name × Nat) := []
  checked : List (Name × Bool) := []

/-- What the resolution knows of the checks of compile-time code: their turns,
and how to run the one of a name. -/
structure CheckRunner where
  checks : Checks
  run : Name → StateT Resolved (Except Rejection) Unit

/-- A step of the resolution, which may find the first error. -/
abbrev ResolveM := ReaderT CheckRunner (StateT Resolved (Except Rejection))

/-- Runs the check of compile-time code that the function `f` is. -/
def runCheck (f : Name) : ResolveM Unit := fun c => c.run f

/-- Runs the checks that the part `x` of the declaration `site` needs. -/
def runNeeded (site : Site) (x : Name) : ResolveM Unit := do
  for (part, fs) in (← read).checks.needed do
    if part == (site, x) then fs.forM runCheck

/-- The step that checks `c`, whose error is at `who`. -/
def checkAt (who : Name) (c : Except CheckError Unit) : ResolveM Unit :=
  match c with
  | .ok _ => pure ()
  | .error e => throw ⟨who, e⟩

/-- A name in a written type: how many containers hold it, and whether it
stands in the type of a function. -/
structure TypeUse where
  name : Name
  depth : Nat
  inFn : Bool

mutual
/-- Whether a function type in `t` repeats the name of a parameter. -/
def repeatsParam : Ty → Bool
  | .list t | .listIter t _ | .array t _ => repeatsParam t
  | .fn ps r _ => (repeatedParam [] ps).isSome || anyRepeatsParam ps || repeatsParam r
  | _ => false

/-- Whether the type of one of the parameters `ps` does (`repeatsParam`). -/
def anyRepeatsParam : FnParams → Bool
  | .nil => false
  | .cons _ _ t ps => repeatsParam t || anyRepeatsParam ps
end

mutual
/-- The names in the type `t`, from left to right, inside `depth`
containers, up to the first repeated parameter name of a function type. One
whose `abi` names no conventions gives none: that is an error before its names
(#1907). A pointer is no container, and what holds it does not hold what it
points to. -/
def typeUses (inFn : Bool) (depth : Nat) : Ty → List TypeUse
  | .struct s => [⟨heldStruct s, depth, inFn⟩]
  | .listIter t (.pointer ..) => typeUses inFn 0 t
  | .list t | .listIter t _ | .array t _ => typeUses inFn (depth + 1) t
  | .fn _ _ (.abi _) => []
  | .fn ps r _ => paramUses [] ps ++ if (repeatedParam [] ps).isSome || anyRepeatsParam ps then [] else typeUses true 0 r
  | _ => []

/-- The names in the types of the parameters `ps` of a function type, up to one
of the names `seen`. -/
def paramUses (seen : List Name) : FnParams → List TypeUse
  | .nil => []
  | .cons x _ t ps => typeUses true 0 t ++
    if x.any seen.contains || repeatsParam t then [] else paramUses (x.toList ++ seen) ps
end

/-- The names `us`, with each applied type, such as `Optional[S]` or
`Tuple[S, Int]`, replaced by the names of its arguments, `fuel` levels
deep. -/
def openUses (prog : Program) : Nat → List TypeUse → List TypeUse
  | 0, us => us
  | fuel + 1, us => us.flatMap fun u =>
    if !isAppliedName u.name then [u] else
    match findStruct prog u.name with
    | none => []
    | some sd =>
      let depth := if isOptionalName u.name then u.depth else u.depth + 1
      openUses prog fuel (sd.fields.flatMap fun (_, t) => typeUses u.inFn depth t)

/-- The names in the type `t`, those in applied types among them. -/
def usesIn (prog : Program) (t : Ty) : List TypeUse :=
  openUses prog (prog.structs.length + 1) (typeUses false 0 t)

/-- The free functions of the name `x`, by index, in the order in which
their declarations stand. Most names asked for are those of structs. -/
def overloadsOf (prog : Program) (x : Name) : List Nat :=
  if !prog.funs.any (baseName ·.name == x) then [] else
  let funs := prog.funs.toArray
  (turnOrder prog).filterMap fun
    | .func i => if funs[i]?.any (baseName ·.name == x) then some i else none
    | .struct .. => none

/-- Resolves the traits that the struct or trait `s` names, each with those it
names itself, `fuel` levels deep. One that is reached from itself is a cycle,
also a struct, which no other may name there. -/
def resolveTraitsIn (prog : Program) : Nat → Name → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    match (← get).traits.lookup s with
    | some true => return
    | some false => throw ⟨s, .recursiveStruct s⟩
    | none => pure ()
    let some sd := findStruct prog s | return
    modify fun st => { st with traits := (s, false) :: st.traits }
    for t in sd.conformances.takeWhile (fun e => nameKind prog (entryTrait e) != .unknown) do
      if (findStruct prog t).isSome then resolveTraitsIn prog fuel t
    checkAt sd.name (checkConformances prog sd)
    modify fun st => { st with traits := (s, true) :: st.traits }

@[inherit_doc resolveTraitsIn]
def resolveTraits (prog : Program) (s : Name) : ResolveM Unit :=
  resolveTraitsIn prog (prog.structs.length + 1) s

/-- Whether the type `t` names something that nothing declares. -/
def namesUnknown (prog : Program) (t : Ty) : Bool :=
  (usesIn prog t).any (nameKind prog ·.name == .unknown)

/-- The program with `Int` for each type of a field or of a parameter of an
initializer that names something unknown, and without unknown traits, so that
what its structs hold can be followed past those errors. -/
def repaired (prog : Program) : Program :=
  let ty (t : Ty) : Ty := if namesUnknown prog t then .int else t
  let decl (fd : FunDecl) := { fd with params := fd.params.map fun p => { p with ty := ty p.ty } }
  { prog with structs := prog.structs.map fun sd => { sd with
      conformances := sd.conformances.filter fun c => c.startsWith "not " || nameKind prog c != .unknown
      fields := sd.fields.map fun (x, t) => (x, ty t)
      init := sd.init.map decl
      replacedInits := sd.replacedInits.map decl } }

/-- Resolves the traits of the structs in the type `t` of a part of a struct,
and with `contents` what those hold that stand inside an applied type or in the
type of a function. -/
def resolvePart (prog : Program) (contents : Name → ResolveM Unit) (t : Ty) : ResolveM Unit := do
  for u in usesIn prog t do
    resolveTraits prog u.name
    if u.depth ≥ 1 && (u.inFn || (typeUses false 0 t).all (·.name != u.name)) then contents u.name

/-- Resolves what each parameter of an initializer and each field of the struct
`sd` needs, up to the first unknown name: its constants and what its type
needs (`resolvePart`). The types that follow a list of lists or a wrong type
are given back, since they come after what that type holds. -/
def resolveParts (prog : Program) (contents : Name → ResolveM Unit) (sd : StructDecl) : ResolveM (List Ty) := do
  unless (checkFieldNames sd).isOk do return []
  let inits := (sd.replacedInits.zipIdx 1).filter (·.1.name == "__init__") ++ sd.init.toList.map (·, 0)
  let parts := inits.flatMap (fun (fd, k) => fd.params.map fun p => (Site.init sd.name k, p.name, p.ty)) ++
    sd.fields.map fun (x, t) => (Site.fields sd.name, x, t)
  let mut later := none
  for (site, x, t) in parts do
    runNeeded site x
    if namesUnknown prog t then break
    runNeeded site (defaultPart x)
    match later with
    | some ts => later := some (t :: ts)
    | none =>
      resolvePart prog contents t
      if (annotationError prog t).isSome || nestedContainer t then later := some []
  return (later.getD []).reverse

/-- Resolves what the struct `s` holds, `fuel` structs deep: its traits, its
parts (`resolveParts`), and then in the same way each struct that lists lead
to, in the order of `resolveRoot`, and at last what the conditions of its traits
and of those of its fields ask about. The struct counts as resolved meanwhile, so its own parts may use
it. -/
def resolveContentsIn (prog : Program) : Nat → Name → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    let before := (← get).structs
    if before.contains s then return
    resolveTraits prog s
    let some sd := findStruct prog s | return
    modify ({ · with structs := s :: before })
    let contents := resolveContentsIn prog fuel
    let later ← resolveParts prog contents sd
    let inner := (← get).structs.filter (· != s)
    let root (prog : Program) := resolveRoot prog (prog.structs.length + 1) inner s
    let outcome := root prog
    let held := match outcome, root (repaired prog) with
      | .ok vs, _ | .error _, .ok vs => vs.reverse
      | .error e, .error _ => [e.decl]
    for v in held do
      unless v == s || (← get).structs.contains v do
        resolveTraits prog v
        modify fun st => { st with structs := v :: st.structs }
        if let some sd := findStruct prog v then
          (← resolveParts prog contents sd).forM (resolvePart prog contents)
      if let .error e := outcome then if e.decl == v then throw e
    let _ ← outcome
    later.forM (resolvePart prog contents)
    for u in ⟨s, 0, false⟩ :: sd.fields.flatMap (usesIn prog ·.2) do
      runNeeded (.fields u.name) traitsPart

@[inherit_doc resolveContentsIn]
def resolveContents (prog : Program) (s : Name) : ResolveM Unit :=
  resolveContentsIn prog (prog.structs.length + 1) s

/-- Resolves the names `us` of a type at `who`: a function's signatures with
`signature`; a struct's traits, and what it holds when at least `least`
containers hold it, or never. With one container fewer, only its traits have to be
known, those with a condition too: so it is where a parameter is read. -/
def resolveUses (prog : Program) (signature : Nat → ResolveM Unit) (who : Name) (least : Option Nat)
    (us : List TypeUse) : ResolveM Unit :=
  for u in us do
    match overloadsOf prog u.name with
    | [] =>
      if (Ty.struct u.name).hidden.isNone && .struct u.name != builtinErrorType then
        if nameKind prog u.name == .unknown then
          let some (x, e) := needlessBrackets prog u.name |
            throw ⟨who, (nameError prog (u.depth ≥ 1 && !u.inFn) u.name).getD (.unknownVariable u.name)⟩
          resolveTraits prog x
          throw ⟨who, e⟩
        if let some (.unknownVariable x) := nameError prog false u.name then throw ⟨who, .unknownVariable x⟩
      resolveTraits prog u.name
      let least := if u.inFn then some 1 else least
      if least.any (· ≤ u.depth) then resolveContents prog u.name
      if least.any (· ≤ u.depth + 1) then runNeeded (.fields u.name) traitsPart
    | is =>
      is.forM signature
      laterDecls prog (← get).structs u.name

/-- The number of containers from which the parameter `p` needs what a
struct holds: a list that is only read needs its elements, one that is `mut`,
`ref`, `out` or `var` does not. A `deinit` that stands on no receiver is an
error before that. -/
def leastDepth (p : Param) : Option Nat :=
  match p.conv with
  | .read => some 1
  | .deinit => none
  | _ => some 2

/-- Resolves the signature of the `i`-th free function: each parameter in
turn, then the result, then its origins (#1031). Entering it again before its
end is a cycle. The conventions of its parameters are checked with it where a
body uses the function (`used`), and else with its own body. -/
def resolveFun (prog : Program) (used : Bool) : Nat → Nat → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, i => do
    let some fd := prog.funs[i]? | return
    let name := baseName fd.name
    match (← get).funs.lookup i with
    | some true => return
    | some false => throw ⟨name, .recursiveStruct name⟩
    | none => pure ()
    modify fun st => { st with funs := (i, false) :: st.funs }
    let own := checkAt fd.name
    own (checkFunctionName fd)
    own (checkOuts fd.name fd.params)
    own (checkParamOrder fd)
    let mut seen : List Name := []
    for p in fd.params do
      runNeeded (.func i) p.name
      resolveUses prog (resolveFun prog true fuel) fd.name (leastDepth p) (usesIn prog p.ty)
      let structs ← resolveParams prog fd.name seen (← get).structs [p]
      modify ({ · with structs })
      own (refPresent prog fd.name fd p.name)
      seen := p.name :: seen
      runNeeded (.func i) (defaultPart p.name)
    runNeeded (.func i) ""
    resolveUses prog (resolveFun prog true fuel) fd.name (some 1) (usesIn prog fd.result)
    let structs ← resolveSignature prog (← get).structs { fd with params := [] }
    modify ({ · with structs })
    if used then own (checkConventions fd.name fd.params)
    if used || fd.name != "main" then
      own (checkSignature prog fd)
      own (refsPresent prog fd.name fd)
      own (originNames prog fd (Thunk.pure true) fd.originNames)
      own (registerOrigins prog fd.name fd (Thunk.pure true) fd.originNames)
      own (checkSpecialFunction fd)
    modify fun st => { st with funs := (i, true) :: st.funs }

/-- Resolves the signature of a free function that something uses. -/
def resolveUsed (prog : Program) (i : Nat) : ResolveM Unit :=
  resolveFun prog true (prog.funs.length + 1) i

/-- Resolves what the name `x`, no variable, declares: the signatures of all
functions of that name and their repeats, or a struct's traits. An instance
of a generic function names the types it is made with first. -/
def resolveName (prog : Program) (x : Name) : ResolveM Unit := do
  if (← read).checks.turns.any (·.1 == x) then return ← runCheck x
  let (x, given) := (decodeInstance x).getD (x, [])
  for a in given do resolveTraits prog a
  let x := baseName x
  match overloadsOf prog x with
  | [] => resolveTraits prog x
  | is =>
    is.forM (resolveUsed prog)
    laterDecls prog (← get).structs x

/-- Resolves the signature of the `j`-th method of the struct `sd`, unless it
is an initializer, which its struct's contents hold. A struct in a list that
it takes or gives has its contents resolved. A type that calls a getter
(`gettersIn`) needs the signature of that first, which is a cycle where it is
entered already. The call goes `fuel` methods deep. -/
def resolveMethodIn (prog : Program) : Nat → Bool → StructDecl → Nat → ResolveM Unit
  | 0, _, _, _ => pure ()
  | fuel + 1, used, sd, j => do
  let some fd := sd.methods[j]? | return
  if initName fd.name || isInstance prog fd.name || (← get).methods.contains (sd.name, j) then return
  modify fun st => { st with methods := (sd.name, j) :: st.methods, entered := (sd.name, j) :: st.entered }
  let getters (seen : List Param) (t : Ty) : ResolveM Unit :=
    (gettersIn prog seen t).forM fun (sd, j) => do
      if (← get).entered.contains (sd.name, j) then
        throw ⟨sd.name ++ ".__getitem__", .recursiveStruct "__getitem__"⟩
      resolveMethodIn prog fuel true sd j
  let who := sd.name ++ "." ++ fd.name
  checkAt who (checkParamOrder fd)
  runNeeded (.fields sd.name) (wherePart fd.name)
  let wrong (p : Param) := p.conv == .deinit && !isOwn sd.name p.ty
  for (p, k) in fd.params.zipIdx do
    getters (fd.params.take k) p.ty
    runNeeded (.method sd.name j) p.name
    resolveUses prog (resolveUsed prog) who (leastDepth p) (usesIn prog p.ty)
    if wrong p then checkAt who (methodHead prog sd.name fd (Thunk.pure false))
    runNeeded (.method sd.name j) (defaultPart p.name)
  getters fd.params fd.result
  runNeeded (.method sd.name j) ""
  resolveUses prog (resolveUsed prog) who (some 1) (usesIn prog fd.result)
  let byValue := Thunk.mk fun _ => used || resolvesBefore prog (some sd.name, fd.name)
  checkAt who (methodHead prog sd.name fd byValue)
  modify fun st => { st with entered := st.entered.erase (sd.name, j) }

@[inherit_doc resolveMethodIn]
def resolveMethod (prog : Program) : Bool → StructDecl → Nat → ResolveM Unit :=
  resolveMethodIn prog ((prog.structs.map (·.methods.length)).sum + 1)

/-- Resolves the member `m` of the struct `s`: what the struct holds, then
the signatures of all methods of that name, those of a type parameter's
bounds among them, and their repeats. -/
def resolveMember (prog : Program) (s m : Name) : ResolveM Unit := do
  resolveContents prog s
  let some sd := findStruct prog s | return
  for sd in sd :: (if sd.archetype then conformedTraits prog sd else []) do
    let mut seen : List Name := []
    let mut again := false
    for (fd, j) in sd.methods.zipIdx do
      if baseName fd.name == baseName m then
        resolveMethod prog true sd j
        again := again || seen.contains fd.name
        seen := fd.name :: seen
    if again then throw ⟨sd.name, .duplicate (baseName m)⟩

/-- Resolves what the structs that a value of the type `t` holds are made
of. -/
def resolveHeld (prog : Program) (t : Ty) : ResolveM Unit :=
  for u in usesIn prog t do unless u.inFn do resolveContents prog u.name

/-- Resolves one need of a statement of the body at `who`. -/
def resolveNeed (prog : Program) (who : Name) : Need → ResolveM Unit
  | .name x => resolveName prog x
  | .type t => resolveUses prog (resolveUsed prog) who (some 2) (usesIn prog t)
  | .holds t => resolveHeld prog t
  | .member (.struct s) m =>
    if isAppliedName s then resolveHeld prog (.struct s) else resolveMember prog s m
  | .member t _ => resolveHeld prog t
  | .fails => pure ()

end MojoGrimoire.Check
