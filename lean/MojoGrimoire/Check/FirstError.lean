import MojoGrimoire.Check.Need
import MojoGrimoire.Check.TypePhase

/-!
Which error of a program is the first (#1597).

A program with several errors shows one, the first in the order in which its
declarations are resolved. A declaration is resolved where something first
needs it (`Need`), and otherwise at its own turn, in two rounds, each in the
order of the text. In the first round each function has its signature, its
unknown decorators and its body checked, one overload after the other, and each struct its traits
and what it holds. In the second each struct and each trait has its members
checked, each name at its first declaration with all its overloads, then the
signatures of what its traits require. Whether each struct meets what they
require comes after both rounds. A declaration that needs itself is a cycle, reported where it is entered for
the second time.

The rounds only choose among the errors of a program that is rejected: what
is accepted does not depend on them (`checkDecls`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What has been resolved: the structs whose contents are, or are being,
resolved; the free functions by index whose signature is being resolved, or,
with `true`, is resolved; and the methods, each its struct and index. -/
structure Resolved where
  structs : List Name := []
  funs : List (Nat × Bool) := []
  methods : List (Name × Nat) := []

/-- A step of the resolution, which may find the first error. -/
abbrev ResolveM := StateT Resolved (Except Rejection)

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
  | .struct s => [⟨s, depth, inFn⟩]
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
their declarations stand. -/
def overloadsOf (prog : Program) (x : Name) : List Nat :=
  (turnOrder prog).filterMap fun
    | .func i => if prog.funs[i]?.any (baseName ·.name == x) then some i else none
    | .struct .. => none

/-- Resolves the traits that the struct or trait `s` names, each with those it
names itself, `fuel` levels deep. -/
def resolveTraitsIn (prog : Program) : Nat → Name → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    let some sd := findStruct prog s | return
    for t in sd.conformances.takeWhile (nameKind prog · != .unknown) do
      if (findTrait prog t).isSome then resolveTraitsIn prog fuel t
    checkAt sd.name (checkConformances prog sd)

@[inherit_doc resolveTraitsIn]
def resolveTraits (prog : Program) (s : Name) : ResolveM Unit :=
  resolveTraitsIn prog (prog.structs.length + 1) s

/-- Resolves what the struct `s` holds (`resolveRoot`), `fuel` structs deep.
First come the traits of the structs that its initializers and its fields
name, up to its first unknown name, and what those hold that stand inside an
applied type or in the type of a function. What follows a list of lists comes
after what that list holds. The struct counts as resolved meanwhile, so its own
parts may use it. -/
def resolveContentsIn (prog : Program) : Nat → Name → ResolveM Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    let before := (← get).structs
    if before.contains s then return
    resolveTraits prog s
    let some sd := findStruct prog s | return
    modify ({ · with structs := s :: before })
    let inits := sd.earlierInits ++ sd.init.toList
    let types := inits.flatMap (·.params.map (·.ty)) ++ sd.fields.map (·.2)
    let known := if (checkFieldNames sd).isOk then
        types.takeWhile fun t => (usesIn prog t).all (nameKind prog ·.name != .unknown)
      else []
    let resolveTy (t : Ty) : ResolveM Unit := for u in usesIn prog t do
      resolveTraits prog u.name
      if u.depth ≥ 1 && (u.inFn || (typeUses false 0 t).all (·.name != u.name)) then
        resolveContentsIn prog fuel u.name
    let n := known.findIdx fun t => (annotationError prog t).isSome || nestedContainer t
    (known.take (n + 1)).forM resolveTy
    let inner := (← get).structs.filter (· != s)
    let structs ← resolveRoot prog (prog.structs.length + 1) inner s
    modify ({ · with structs })
    (known.drop (n + 1)).forM resolveTy

@[inherit_doc resolveContentsIn]
def resolveContents (prog : Program) (s : Name) : ResolveM Unit :=
  resolveContentsIn prog (prog.structs.length + 1) s

/-- Resolves the names `us` of a type at `who`: a function's signatures with
`signature`; a struct's traits, and what it holds when at least `least`
containers hold it, or never. -/
def resolveUses (prog : Program) (signature : Nat → ResolveM Unit) (who : Name) (least : Option Nat)
    (us : List TypeUse) : ResolveM Unit :=
  for u in us do
    match overloadsOf prog u.name with
    | [] =>
      if nameKind prog u.name == .unknown && (Ty.struct u.name).hidden.isNone then
        throw ⟨who, .unknownVariable u.name⟩
      resolveTraits prog u.name
      if (if u.inFn then some 1 else least).any (· ≤ u.depth) then resolveContents prog u.name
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
turn, then the result. Entering it again before its end is a cycle. The
names of its origin are resolved with it where a body uses the function
(`used`), and else with its own body. -/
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
      resolveUses prog (resolveFun prog true fuel) fd.name (leastDepth p) (usesIn prog p.ty)
      let structs ← resolveParams prog fd.name seen (← get).structs [p]
      modify ({ · with structs })
      seen := p.name :: seen
    resolveUses prog (resolveFun prog true fuel) fd.name (some 1) (usesIn prog fd.result)
    let structs ← resolveSignature prog (← get).structs { fd with params := [] }
    modify ({ · with structs })
    if used then
      own (checkConventions fd.name fd.params)
      own (checkSignature prog fd)
      own (originNames prog fd (Thunk.pure true) (fd.origin.getD []))
      own (registerOrigins prog fd (Thunk.pure true) (fd.origin.getD []))
    modify fun st => { st with funs := (i, true) :: st.funs }

/-- Resolves the signature of a free function that something uses. -/
def resolveUsed (prog : Program) (i : Nat) : ResolveM Unit :=
  resolveFun prog true (prog.funs.length + 1) i

/-- Resolves what the name `x`, no variable, declares: the signatures of all
functions of that name and their repeats, or a struct's traits. An instance
of a generic function names the types it is made with first. -/
def resolveName (prog : Program) (x : Name) : ResolveM Unit := do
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
it takes or gives has its contents resolved. -/
def resolveMethod (prog : Program) (used : Bool) (sd : StructDecl) (j : Nat) : ResolveM Unit := do
  let some fd := sd.methods[j]? | return
  if initName fd.name || isInstance prog fd.name || (← get).methods.contains (sd.name, j) then return
  modify fun st => { st with methods := (sd.name, j) :: st.methods }
  let who := sd.name ++ "." ++ fd.name
  checkAt who (checkParamOrder fd)
  let wrong (p : Param) := p.conv == .deinit && p.ty != .struct sd.name
  for p in fd.params do
    resolveUses prog (resolveUsed prog) who (leastDepth p) (usesIn prog p.ty)
    if wrong p then checkAt who (methodSignature prog sd.name fd (Thunk.pure false))
  resolveUses prog (resolveUsed prog) who (some 1) (usesIn prog fd.result)
  let byValue := Thunk.mk fun _ => used || resolvesBefore prog (some sd.name, fd.name)
  checkAt who (methodSignature prog sd.name fd byValue)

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

/-- The least `n` between `low` and `low + size` for which `fails n` holds,
if it holds from some point on. -/
def leastFailing (fails : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | fuel + 1, low, size =>
    if size == 0 then low else
    let half := size / 2
    if fails (low + half) then leastFailing fails fuel low half
    else leastFailing fails fuel (low + half + 1) (size - half - 1)

/-- Goes through the body `fd` at `who`, which `check` checks: each statement
has what it needs resolved, and then its own error, if it has one. An unknown
name comes in the order of the text among the needs of its statement. A name
of the prelude is never unknown: that its use is not covered here is no error
of the program, which the errors after it come before. -/
def resolveBody (prog : Program) (who : Name) (fd : FunDecl)
    (check : FunDecl → Except CheckError BodyResult) : ResolveM Unit := do
  let needs := bodyNeeds prog fd
  match check fd with
  | .ok _ => for ns in needs do ns.forM (resolveNeed prog who)
  | .error e =>
    if let .unknownVariable x := e then if builtinName prog x then return
    let fails (n : Nat) : Bool := !(check { fd with body := (firstStmts n fd.body).1 }).isOk
    let n := leastFailing fails (needs.length + 1) 0 needs.length
    for ns in needs.take (n - 1) do ns.forM (resolveNeed prog who)
    if n > 0 then
      let before := (needs[n - 1]?.getD []).takeWhile fun need => match need, e with
        | .name x, .unknownVariable y => x != y
        | .fails, _ => false
        | _, _ => true
      before.forM (resolveNeed prog who)
    let _ ← located who (.error e)

/-- The members `ms` of the struct `sd` in the order of their turns: each name
where it is first declared, with all its overloads. -/
def membersByName (sd : StructDecl) (ms : List Member) : List Member :=
  let named := ms.filterMap fun m => (memberName sd m).map fun n => (baseName n, m)
  (named.map (·.1)).eraseDups.flatMap fun n => (named.filter (·.1 == n)).map (·.2)

/-- The body of the member `m` of the struct `sd`, as a function. -/
def memberBody (sd : StructDecl) : Member → Option FunDecl
  | .init => sd.init
  | .deinit => sd.deinit.map (deinitDecl sd.name)
  | .method j => sd.methods[j]?
  | .field _ => none

/-- The struct `sd` with the body of its member `m` replaced by that of
`fd`. -/
def withMemberBody (sd : StructDecl) (m : Member) (fd : FunDecl) : StructDecl :=
  match m with
  | .init => { sd with init := some fd }
  | .deinit => { sd with deinit := some fd.body }
  | .method j => { sd with methods := sd.methods.set j fd }
  | .field _ => sd

/-- The turn of a declaration in the first round. A default method is a member
of its trait, and so has its turn in the second (#2057). -/
def firstRound (prog : Program) (resolved : List Name) : Decl → ResolveM Unit
  | .func i => do
    let some fd := prog.funs[i]? | return
    if isInstance prog fd.name || isDefaultName fd.name then return
    resolveFun prog false (prog.funs.length + 1) i
    if fd.name == "main" then
      checkAt "main" (checkSignature prog fd)
      unless fd.params.isEmpty && fd.result == .noneType do throw ⟨"main", .noMain⟩
    checkAt fd.name (unknownDecorators prog .function fd.name)
    resolveBody prog fd.name fd (checkFun prog false .type .ends · resolved)
    laterDecls prog (← get).structs fd.name
  | .struct i _ => match prog.structs[i]? with
    | some sd => resolveContents prog sd.name
    | none => pure ()

/-- The turn of a declaration in the second round: the members of a struct
(as in `checkStruct`), the signatures of what its traits require, and what
is left to check of it once its members are. -/
def secondRound (prog : Program) (resolved : List Name) : Decl → ResolveM Unit
  | .func i => do
    let some fd := prog.funs[i]? | return
    if isDefaultName fd.name then
      resolveFun prog false (prog.funs.length + 1) i
      resolveBody prog fd.name fd (checkFun prog false .type .ends · resolved)
  | .struct i ms => do
    let some sd := prog.structs[i]? | return
    if sd.trait then
      if let some (_, t) := sd.fields.head? then throw ⟨sd.name, .invalidType t⟩
    let ordered := (membersByName sd ms).filter (!suppliedMethod sd ·)
    for m in ordered do
      if let .method j := m then resolveMethod prog false sd j
      if let some n := repeatedBefore sd ordered m then throw ⟨sd.name, .duplicate n⟩
      if let some fd := memberBody sd m then
        if let some (who, _) := memberCheck prog false sd resolved m then
          resolveBody prog who fd fun fd =>
            match memberCheck prog false (withMemberBody sd m fd) resolved m with
            | some (_, check) => check .type .ends
            | none => pure (none, [])
      if m == .init then checkCopying prog sd
    for t in conformedTraits prog sd do
      for j in List.range t.methods.length do resolveMethod prog false t j
    match checkStruct prog false sd ms resolved with
    | .error ⟨_, .traitConformance _ "Comparable"⟩ | .ok _ => pure ()
    | .error e => throw e

/-- Whether a struct meets what its traits require, looked at after both
rounds. -/
def lastRound (prog : Program) : Decl → ResolveM Unit
  | .func _ => pure ()
  | .struct i _ => do
    let some sd := prog.structs[i]? | return
    if sd.trait then return
    if let some k := unmetTrait prog sd then throw ⟨sd.name, .traitConformance sd.name k⟩
    checkAt sd.name (checkComparable sd)

/-- Resolves the declarations of the program in their order, up to the first
error. The main file of a program of several comes first, whole (#1817). -/
def resolveProgram (prog : Program) : ResolveM Unit := do
  let structs := prog.structs.map (·.name)
  checkAt "" (checkDistinct structs)
  if let some s := structs.find? fun s => (findFun prog s).isSome then
    throw ⟨"", .duplicate s⟩
  let resolved := resolvedInOrder prog
  let inMain (d : Decl) : Bool := !(match d with
    | .func i => prog.funs[i]?.map FunDecl.name
    | .struct i _ => prog.structs[i]?.map StructDecl.name).any (ofOtherFile prog.mark)
  let (main, others) := (turnOrder prog).span inMain
  for ds in [main, others] do
    ds.forM (firstRound prog resolved)
    ds.forM (secondRound prog resolved)
    ds.forM (lastRound prog)

/-- Checks every declaration (`checkTypes`) and that each struct meets what
its traits require (`traits`, by default `checkTraitRequirements`), and gives the
missing returns, which are reported later. The error of a rejected program is the first in the
order of resolution (`resolveProgram`). -/
def checkDecls (prog : Program) (strict : Bool)
    (traits : Unit → Except Rejection Unit := fun _ => checkTraitRequirements prog) :
    Except Rejection (List Rejection) :=
  let checked : Except Rejection (List Rejection) := do
    let missing ← checkTypes prog strict
    traits ()
    pure missing
  match checked with
  | .ok missing => .ok missing
  | .error e => match (resolveProgram prog).run {} with
    | .error first => .error first
    | .ok _ => .error e

end MojoGrimoire.Check
