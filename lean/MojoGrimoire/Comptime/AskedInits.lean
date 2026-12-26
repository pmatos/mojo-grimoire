import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Core.Turns

/-!
The initializers that a trait asks for (#1689).

A body that takes a type parameter `X: Tr` creates a value of it, `X(3)`, with an
initializer that `Tr` asks for, and `Defaultable` asks for one that takes nothing.
The call is checked once, against that declaration: the trait's own default values
fill what the call leaves out, and the struct's play no part. In the program that
runs, the call names the initializer of the struct that has these parameters, so
another one of the struct that would fit as well is not in question
(`tests/sweep/defaults/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- An initializer that a trait asks for: its name in `Program.defaults` and its
declaration, whose first parameter is the new value. -/
structure AskedInit where
  key : Name
  decl : FunDecl

/-- The one that `Defaultable` asks for. -/
def defaultableInit : AskedInit :=
  ⟨"Defaultable.__init__", ⟨"__init__", [⟨.out, "self", .struct "Self"⟩], .noneType, [], none, false⟩⟩

/-- The initializers that the trait `tr` declares. -/
def declaredInits (tr : StructDecl) : List AskedInit :=
  ((tr.methods.filter (·.name == "__init__")).zipIdx).map fun (fd, i) =>
    ⟨tr.name ++ "." ++ overloadName "__init__" i, FunDecl.renameStruct tr.name "Self" fd⟩

/-- The initializers that the traits of the type parameter with the archetype `sd` ask
for in the program `p`, each once. -/
def askedInits (p : Program) (sd : StructDecl) : List AskedInit :=
  let own := (conformedTraits p sd).flatMap declaredInits
  let given := if (boundNames p (p.structs.length + 1) sd.conformances).contains "Defaultable" then [defaultableInit] else []
  (own ++ given).foldl (init := []) fun as a =>
    if as.any fun b => (b.decl.params.drop 1).map (·.ty) == (a.decl.params.drop 1).map (·.ty) then as else as ++ [a]

/-- What a call sees of the parameters of the initializer `a` after the first. -/
def AskedInit.formals (p : Program) (a : AskedInit) : List Formal :=
  Check.formals ((p.markers.lookup a.key).getD {}) ((p.defaults.lookup a.key).getD []) a.decl.params

/-- The name of the initializer of the struct `sd` of the program `p` whose parameters
have the types `ts`, as the program names it once `Defaultable` has given its own. -/
def witnessInit? (p : Program) (sd : StructDecl) (ts : List Ty) : Option Name :=
  let inits := sd.earlierInits ++ sd.init.toList
  let derived := derivesInit p sd && sd.fields.all (conformsTo p ·.2 "Defaultable")
  match inits.findIdx? fun fd => (fd.params.drop 1).map (·.ty) == ts with
  | some i => some (if i + 1 == inits.length && !derived then sd.name else overloadName sd.name (i + 1))
  | none => if derived && ts.isEmpty then some sd.name else none

/-- The call that creates a value of the struct `x` with the arguments `args` by its
initializer that `a` asks for, or none when the struct has it in another form. -/
def AskedInit.call? (r : Reader) (a : AskedInit) (x : Name) (args : List Expr) : M (Option Expr) := do
  let st ← get
  let some sd := findStruct st.out x | return none
  let sc : Scope := { names := [("Self", .type (.struct x))], within := declScope a.key, static := true }
  let ps := a.decl.params.drop 1
  let some f := witnessInit? st.out sd (← ps.mapM fun p => r.ty sc p.ty) | return none
  let (names, values) := (args.map splitKeyword).unzip
  let fs := a.formals st.source
  let places ← match bindArgs fs names with
    | .ok places => pure places
    | .error why => return some (.call (misboundCallee why) values)
  let slots := (ps.zip (fs.zip places)).zipIdx
  let all ← slots.filterMapM fun ((p, f, i), j) => do
    match i.bind fun i => (values[i]?).map (i, ·), f.default with
    | some (i, e), _ => pure (some (i, j, e))
    | none, some e =>
      let before := (ps.take j).map fun q => (q.name, Meaning.dynamic)
      pure (some (args.length + j, j, ← defaultValue r { sc with names := before ++ sc.names } p e))
    | none, none => pure none
  let all := (all.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  let turns := all.map (·.1)
  let turns := if turns == List.range turns.length then [] else turns
  pure (some (.call (boundCallee (turnedCallee turns f)) (all.map (·.2))))

/-- The call with the text `call` that creates a value of the type `x` with the arguments
`args`, where a type parameter stood for `x` whose traits ask for an initializer. The
pass that checks every declaration chooses it, and the copies of the body keep the
choice. -/
def askedConstruction? (r : Reader) (sc : Scope) (x call : Name) (args : List Expr) : M (Option Expr) := do
  let st ← get
  let site := s!"{st.current} {call}"
  if !st.checking then
    let some k := st.viaTrait.lookup site | return none
    let asked := (st.source.structs.filter (·.trait)).flatMap declaredInits
    let some a := (defaultableInit :: asked).find? (·.key == k) | return none
    return ← a.call? r x args
  let some sd := (findStruct st.out x).filter (·.archetype) | return none
  let asked := askedInits st.source sd
  if asked.isEmpty || asked.any (fun a => (a.formals st.source).any (·.kind matches .variadic | .keywords)) then return none
  -- What copies or moves a value is one more initializer, beside which a misfit has no reason of its own.
  let chosen ← match asked with
    | [a] => if lacksBound st.out (.struct x) "Movable" then pure (.ok a) else choose asked
    | _ => choose asked
  match chosen with
  | .error f => pure (if copies then none else some (.call f args))
  | .ok a =>
    modify fun st => { st with viaTrait := (site, a.key) :: st.viaTrait }
    a.call? r x args
where
  /-- Whether the call copies or moves a value by the name of its argument. -/
  copies : Bool := args matches [.call "$keyword copy" _] | [.call "$keyword move" _]
  /-- The one of `asked` that the arguments fit best, or the callee that stands for the error. -/
  choose (asked : List AskedInit) : M (Except Name AskedInit) := do
    let self := [("Self", Meaning.type (.struct x))]
    let rivals := asked.zipIdx.map fun (a, i) =>
      ({ index := i, key := a.key, params := a.decl.params.tail, sig := {}, skipped := 1 } : Rival)
    let found ← chooseRival r sc x rivals self args fun _ => pure []
    pure (found.bind fun c => (asked[c.index]?).elim (.error (noMatchName x)) .ok)

end MojoGrimoire.Comptime
