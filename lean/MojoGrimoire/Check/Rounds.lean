import MojoGrimoire.Check.FirstError

/-!
The turns of the declarations that nothing needs earlier (#1597).

They come in rounds, each in the order of the text. In the first round each
function has its signature, its unknown decorators and its body checked, one
overload after the other, each struct its traits and what it holds, and each
constant of the file its value. In the second each struct and each trait has its members
checked, each name at its first declaration with all its overloads, then the
signatures of what its traits require; the constants of a function that
nothing uses have their turn there too. Whether each struct meets what its
traits require comes after both, and last the unused constants of methods.

The rounds only choose among the errors of a program that is rejected: what
is accepted does not depend on them (`checkDecls`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The least `n` between `low` and `low + size` for which `fails n` holds,
if it holds from some point on. -/
def leastFailing (fails : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | fuel + 1, low, size =>
    if size == 0 then low else
    let half := size / 2
    if fails (low + half) then leastFailing fails fuel low half
    else leastFailing fails fuel (low + half + 1) (size - half - 1)

/-- Those of the needs `ns` of a statement that come before its error `e`. An
unknown name comes in the order of the text among them. The name of a struct is
none: the error is that of a member that only a value of the struct has, which
the struct is resolved for first. -/
def neededBefore (prog : Program) (e : CheckError) : List Need → List Need
  | [] => []
  | .fails :: _ => []
  | .name x :: ns =>
    if e != .unknownVariable x then .name x :: neededBefore prog e ns
    else if (findStruct prog x).isSome then .name x :: ns.take 1 else []
  | n :: ns => n :: neededBefore prog e ns

/-- Goes through the body `fd` at `who`, which `check` checks: each statement
has what it needs resolved, and then its own error, if it has one
(`neededBefore`). A name
of the prelude is never unknown: that its use is not covered here is no error
of the program, which the errors after it come before. -/
def resolveBody (prog : Program) (who : Name) (fd : FunDecl)
    (check : FunDecl → Except CheckError BodyResult) : ResolveM Unit := do
  let needs := bodyNeeds prog fd
  match check fd with
  | .ok _ => for ns in needs do ns.forM (resolveNeed prog who)
  | .error e =>
    if let .unknownVariable x := e then if x != "std" && builtinName prog x then return
    let fails (n : Nat) : Bool := !(check { fd with body := (firstStmts n fd.body).1 }).isOk
    let n := leastFailing fails (needs.length + 1) 0 needs.length
    for ns in needs.take (n - 1) do ns.forM (resolveNeed prog who)
    if n > 0 then
      (neededBefore prog e (needs[n - 1]?.getD [])).forM (resolveNeed prog who)
    let _ ← located who (.error e)

/-- Runs the check `f` of compile-time code, once: of a constant of a struct,
after what the struct holds. What it needs comes last. A check that needs itself is a cycle. -/
def resolveCheck (prog : Program) (resolved : Resolutions) (f : Name) : ResolveM Unit := do
  if let some (.member s _) := (← read).checks.turns.lookup f then resolveContents prog s
  match (← get).checked.lookup f with
  | some true => return
  | some false => throw ⟨f, .recursiveStruct f⟩
  | none => pure ()
  modify fun st => { st with checked := (f, false) :: st.checked }
  if let some fd := prog.funs.find? (·.name == f) then
    resolveBody prog f fd (checkFun prog false .type .ends · resolved)
  for g in ((← read).checks.held.lookup f).getD [] do
    if let some i := prog.funs.findIdx? (·.name == g) then resolveFun prog false (prog.funs.length + 1) i
    runCheck g
  modify fun st => { st with checked := (f, true) :: st.checked }

/-- Runs the checks of `checks`, which need one another at most `fuel` deep. -/
def checkRunner (prog : Program) (resolved : Resolutions) (checks : Checks) : Nat → CheckRunner
  | 0 => { checks, run := fun _ => pure () }
  | fuel + 1 => { checks, run := fun f => (resolveCheck prog resolved f).run (checkRunner prog resolved checks fuel) }

/-- Runs the checks whose turn `now` tells. -/
def runTurns (now : Turn → Bool) : ResolveM Unit := do
  for (f, t) in (← read).checks.turns do if now t then runCheck f

/-- The members `ms` of the struct `sd` in the order of their turns: each name
where it is first declared, with all its overloads. Each comes with the number
of members before that place. -/
def membersByName (sd : StructDecl) (ms : List Member) : List (Nat × Member) :=
  let named := ms.zipIdx.filterMap fun (m, i) => (memberName sd m).map fun n => (baseName n, i, m)
  (named.map (·.1)).eraseDups.flatMap fun n =>
    let same := named.filter (·.1 == n)
    same.map fun (_, _, m) => ((same.head?.map (·.2.1)).getD 0, m)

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

/-- Checks the default methods that the trait `sd` has under the name `m`, each
of which is a function of the program (`defaultName`). -/
def resolveDefaults (prog : Program) (resolved : Resolutions) (sd : StructDecl) (m : Name) : ResolveM Unit := do
  for (fd, i) in prog.funs.zipIdx do
    if defaultOf? sd.name fd.name == some m then
      resolveFun prog false (prog.funs.length + 1) i
      resolveBody prog fd.name fd (checkFun prog false .type .ends · resolved)
      runTurns (· == .unused (baseName fd.name))

/-- The turn of a declaration in the first round. A default method is a member
of its trait, and so has its turn in the second (#2057). -/
def firstRound (prog : Program) (resolved : Resolutions) : Decl → ResolveM Unit
  | .func i => do
    let some fd := prog.funs[i]? | return
    if let some t := (← read).checks.turns.lookup fd.name then
      if t == .file then runCheck fd.name
      return
    if isInstance prog fd.name || isDefaultName fd.name then return
    resolveFun prog false (prog.funs.length + 1) i
    if fd.name == "main" then
      checkAt "main" (checkSignature prog fd)
      unless fd.params.isEmpty && fd.result == .noneType do throw ⟨"main", .noMain⟩
    resolveBody prog fd.name fd (checkFun prog false .type .ends · resolved)
    checkAt fd.name (unknownDecorators prog .function fd.name)
    if (laterDecl prog fd.name).isSome then
      ((overloadsOf prog fd.name)[1]?).forM (resolveFun prog false (prog.funs.length + 1))
    laterDecls prog (← get).structs fd.name
  | .struct i _ => match prog.structs[i]? with
    | some sd => do
      if sd.trait then
        if let some (_, t) := sd.fields.head? then throw ⟨sd.name, .invalidType t⟩
      resolveContents prog sd.name
      runTurns (· == .twice sd.name)
    | none => pure ()

/-- The members `ms` of the struct number `i` in the parts that have turns of their own, each with whether it is the
struct's: those of the extensions above the struct, its own, and those of the extensions below it. -/
def memberParts (prog : Program) (i : Nat) (sd : StructDecl) (ms : List Member) : List (List Member × Bool) :=
  if prog.mark.isEmpty || (prog.extensionsOf sd.name).isEmpty then [(ms, true)] else
  let order := prog.order
  let turnOf (e : Extension) := order.findIdx fun d => match d with
    | .func j => (prog.funs[j]?).any (·.name == e.head)
    | _ => false
  let own := order.findIdx fun d => match d with
    | .struct j _ => i == j
    | _ => false
  let numbers := ((prog.extensionsOf sd.name).filter fun e => turnOf e < own).map (·.number)
  let extensionAt : Member → Option Nat
    | .method j => ((sd.methods[j]?).map (·.name)).bind fun m => prog.extensionOf (sd.name ++ "." ++ m)
    | _ => none
  let (own, added) := ms.partition fun m => (extensionAt m).isNone
  let (above, below) := added.partition fun m => (extensionAt m).any numbers.contains
  [(above, false), (own, true), (below, false)]

/-- The turn of a declaration in the second round: the members of a struct
(as in `checkStruct`), the signatures of what its traits require, and what
is left to check of it once its members are. -/
def secondRound (prog : Program) (resolved : Resolutions) : Decl → ResolveM Unit
  | .func i => do
    let some fd := prog.funs[i]? | return
    unless isDefaultName fd.name do runTurns (· == .unused (baseName fd.name))
  | .struct i ms => do
    let some sd := prog.structs[i]? | return
    -- The body of a closure has its turn where the closure stands.
    if prog.funs.any (·.name == sd.name ++ ".body") then return
    let constants (s : Name) (n : Nat) := runTurns fun
      | .member s' before => s == s' && before ≤ n
      | _ => false
    let places := (membersByName sd ms).filter (!suppliedMethod sd ·.2)
    let ordered := places.map (·.2)
    for (part, isOwn) in memberParts prog i sd ms do
      for (n, m) in places.filter (part.contains ·.2) do
        if isOwn then constants sd.name n
        checkAt sd.name (checkFieldsBefore sd ms m)
        if let .method j := m then
          resolveMethod prog false sd j
          if sd.trait then ((sd.methods[j]?).map (·.name)).forM (resolveDefaults prog resolved sd ·)
        if let some n := repeatedBefore sd ordered m then repeatedMethod prog sd.name n
        if let some fd := memberBody sd m then
          if let some (who, _) := memberCheck prog false sd resolved m then
            resolveBody prog who fd fun fd =>
              match memberCheck prog false (withMemberBody sd m fd) resolved m with
              | some (_, check) => check .type .ends
              | none => pure (none, [])
            if m matches .method _ then checkAt who (unknownDecorators prog .method (sd.name ++ "." ++ fd.name))
        if m == .init then checkCopying prog sd
      if isOwn then
        constants sd.name part.length
        if sd.trait then
          for fd in prog.funs do
            if let some x := defaultOf? sd.name fd.name then
              unless sd.methods.any (·.name == x) do resolveDefaults prog resolved sd x
        for t in conformedTraits prog sd do
          constants t.name t.methods.length
          for j in List.range t.methods.length do resolveMethod prog false t j
        match checkStruct prog false sd part resolved with
        | .error ⟨_, .traitConformance _ "Comparable"⟩ | .ok _ => pure ()
        | .error e => throw e
    constants sd.name ms.length

/-- Whether a struct meets what its traits require, looked at after both
rounds: the constants they promise, then the methods. -/
def lastRound (prog : Program) : Decl → ResolveM Unit
  | .func _ => pure ()
  | .struct i _ => do
    let some sd := prog.structs[i]? | return
    if sd.trait || sd.archetype then return
    runTurns (· == .promised sd.name)
    if let some k := unmetTrait prog sd then throw ⟨sd.name, .traitConformance sd.name k⟩
    checkAt sd.name (checkComparable prog sd)

/-- Resolves the declarations of the program in their order, up to the first
error. The main file of a program of several comes first, whole (#1817). `resolved`
is what the callees of the program resolve to. -/
def resolveProgram (prog : Program) (resolved : Resolutions) : ResolveM Unit := do
  runTurns (· == .repeated)
  checkAt "" (checkFileNames prog)
  let inMain (d : Decl) : Bool := !(match d with
    | .func i => prog.funs[i]?.map FunDecl.name
    | .struct i _ => prog.structs[i]?.map StructDecl.name).any (ofOtherFile prog.mark)
  let (main, others) := (turnOrder prog).span inMain
  for ds in [main, others] do
    ds.forM (firstRound prog resolved)
    ds.forM (secondRound prog resolved)
    ds.forM (lastRound prog)
  runTurns fun t => t matches .unused _

/-- The first trait that inherits from itself, through any number of others. -/
def traitCycle (prog : Program) : Option Name :=
  (prog.structs.find? fun sd => sd.trait && (conformedTraits prog sd).any (·.name == sd.name)).map (·.name)

/-- Checks every declaration (`checkTypes`), that no trait inherits from
itself and that each struct meets what
its traits require (`traits`, by default `checkTraitRequirements`), and gives the
missing returns, which are reported later. The error of a rejected program is the first in the
order of resolution (`resolveProgram`), where `checks` tells the functions
that check compile-time code. That order also finds the constants that need
themselves through what a struct holds. -/
def checkDecls (prog : Program) (strict : Bool) (checks : Checks := {})
    (traits : Unit → Except Rejection Unit := fun _ => checkTraitRequirements prog)
    (resolved : Resolutions := resolvedInOrder prog) : Except Rejection (List Rejection) :=
  let checked : Except Rejection (List Rejection) := do
    let missing ← checkTypes prog strict resolved
    if let some t := traitCycle prog then throw ⟨t, .recursiveStruct t⟩
    traits ()
    pure missing
  let runner := checkRunner prog resolved checks (checks.turns.length + 1)
  let inOrder (_ : Unit) := ((resolveProgram prog resolved).run runner).run {}
  match checked with
  | .ok missing =>
    if checks.turns.isEmpty then .ok missing else
    match inOrder () with
    | .error ⟨f, .recursiveStruct x⟩ => .error ⟨f, .recursiveStruct x⟩
    | _ => .ok missing
  | .error e => match inOrder () with
    | .error first => .error first
    | .ok _ => .error e

end MojoGrimoire.Check
