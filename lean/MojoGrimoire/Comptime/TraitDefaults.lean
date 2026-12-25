import MojoGrimoire.Comptime.Request
import MojoGrimoire.Comptime.Inferred

/-!
The default values that a trait declares for its methods (#1689).

A body that takes a type parameter is checked once, against the bounds of the
parameter. So `x.f()` on a value of the type `X: Tr` leaves out what `Tr.f`
gives a default value, and takes the trait's value, whatever the method of the
struct declares. A call on the struct itself takes the struct's
(`tests/sweep/defaults/README.md`).

The pass that checks every declaration finds which calls these are, since there
the type of the receiver is that of a parameter. In the program that runs, the
receiver is a value of a struct, and such a call gets the trait's values as
arguments.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether a trait of the program `p` gives a default value to a parameter of
its method `m`. -/
def traitGives (p : Program) (m : Name) : Bool :=
  p.structs.any fun sd => sd.trait && (p.defaults.lookup (sd.name ++ "." ++ m)).isSome

/-- Whether some struct of the program `p` has both a static method `m` and
another one. A call through a trait runs the one that the trait asks for
(`tests/sweep/static-methods/README.md`, #1819). -/
def mixesStatic (p : Program) (m : Name) : Bool :=
  p.structs.any fun sd => sd.statics.any (baseName · == m) && sd.methods.countP (·.name == m) > 1

/-- The arguments `args` of a call of a method that the trait `tr` declares as
`req`, with the values that the trait gives to the parameters left over, where
`names` are in scope. The parameters have the names `own` in the struct. -/
def filledFrom (r : Reader) (tr : StructDecl) (req : FunDecl) (names : List (Name × Meaning)) (own : List Name)
    (receiver : Bool) (args : List Expr) : M (List Expr) := do
  let source := (← get).source
  let key := tr.name ++ "." ++ req.name
  let ps := if receiver then req.params.drop 1 else req.params
  let fs := formals ((source.markers.lookup key).getD {}) ((source.defaults.lookup key).getD []) req.params
  let fs := if receiver then fs.drop 1 else fs
  let .ok taken := bindArgs fs (args.map (splitKeyword · |>.1)) | return args
  let slots := (ps.zip fs).zip (taken.zip own)
  let rest ← slots.filterMapM fun ((p, f), (i, x)) => do
    match i, f.default with
    | none, some e =>
      let before := (req.params.takeWhile (·.name != p.name)).map fun q => (q.name, Meaning.dynamic)
      let e ← defaultValue r { names := before ++ names, within := declScope key, static := true } p e
      pure (some (f.kind == .positional, if f.kind == .positional then e else keywordArg x e))
    | _, _ => pure none
  let renamed := args.zipIdx.map fun (e, j) => match splitKeyword e with
    | (some _, v) => ((slots.find? (·.2.1 == some j)).map fun s => keywordArg s.2.2 v).getD e
    | (none, _) => e
  let (plain, named) := renamed.partition fun e => (splitKeyword e).1.isNone
  pure (plain ++ (rest.filter (·.1)).map (·.2) ++ named ++ (rest.filter (!·.1)).map (·.2))

/-- Whether a call with the arguments `args` of the method `m` of the type
parameter with the declaration `sd` fits two methods of its traits that differ
only in parameters that have default values. -/
def fitsTwo (p : Program) (sd : StructDecl) (m : Name) (args : List Expr) : Bool :=
  let names := args.map (splitKeyword · |>.1)
  let ms := (conformedTraits p sd).flatMap fun tr => (tr.methods.zipIdx.filter (·.1.name == m)).filterMap fun (fd, k) => do
    guard ((signature? p (methodKey tr k)).isNone && !tr.statics.contains m)
    let key := s!"{tr.name}.{overloadName m ((tr.methods.take k).countP (·.name == m))}"
    let fs := formals ((p.markers.lookup key).getD {}) ((p.defaults.lookup key).getD []) fd.params
    let taken ← (bindArgs (fs.drop 1) names).toOption
    let types := (fd.params.drop 1).map fun q => settledType p sd (Ty.renameStruct tr.name sd.name q.ty)
    pure (types.length, ((types.zip taken).filterMap fun (t, i) => i.map (·, t)).mergeSort (·.1 ≤ ·.1))
  ms.zipIdx.any fun ((n, a), i) => (ms.take i).any fun (k, b) => n != k && a == b

/-- The type `t` of an error that the program `source` declares, if it has no
parameters in brackets, and `Error`. -/
def plainError? (source : Program) (t : Ty) : Option Ty :=
  if t == errorType then some t else
  match t with
  | .struct s => (source.structs.find? (·.name == s)).bind fun sd =>
      if sd.trait || (signature? source s).any (· != {}) then none else some t
  | _ => none

/-- The type of the errors of the declaration `fd` of the program `source`
(`plainError?`), if it raises any. -/
def declaredError? (source : Program) (fd : FunDecl) : Option Ty :=
  if fd.raises then plainError? source (raisedTy source fd) else none

/-- What marks a call of a method on a value of a type parameter whose trait says
that it raises (`State.viaTrait`), after the text of the call. -/
def boundRaises : String := " raises"

/-- Notes the call of the method `m` of `p`, whose type `ty` finds, if a trait of a
type parameter says that it raises an error of a type of its own. -/
def noteBoundError (p : Place) (m : Name) (ty : M (Option Ty)) : M Unit := do
  let st ← get
  if !st.checking || !st.source.structs.any fun sd => sd.trait && sd.methods.any fun fd =>
      fd.name == m && (declaredError? st.source fd).isSome then return
  let some (.struct x) ← ty | return
  let some sd := findStruct (← get).out x | return
  if !sd.archetype then return
  let some tr := (conformedTraits st.source sd).find? (·.methods.any (·.name == m)) | return
  modify fun st => { st with viaTrait := (s!"{st.current} {Print.placeText p}.{m}{boundRaises}", tr.name) :: st.viaTrait }

/-- The arguments `args` of the call of the method `m` of `p`, whose type `ty`
finds, with those that the trait of a type parameter gives. -/
def withTraitValues (r : Reader) (p : Place) (m : Name) (ty : M (Option Ty)) (args : List Expr) : M (List Expr) := do
  noteBoundError p m ty
  let st ← get
  if !traitGives st.source m && !mixesStatic st.source m then return args
  let call := s!"{st.current} {Print.placeText p}.{m}"
  -- Where one trait asks for a static method and another for one of a value, `p` is a value.
  let traitsOf (sd : StructDecl) :=
    let trs := (conformedTraits st.source sd).filter (·.methods.any (·.name == m))
    (trs.find? (!·.statics.contains m)).or trs.head?
  let some (.struct x) ← ty | return args
  if st.checking then
    let some sd := findStruct (← get).out x | return args
    unless sd.archetype do return args
    let some tr := traitsOf sd | return args
    if fitsTwo st.source sd m args then addExtra (.expr (.call (← marked (.ambiguousCall m)) []))
    modify fun st => { st with viaTrait := (call, tr.name) :: st.viaTrait }
    if traitGives st.source m && ((← get).out.defaults.lookup (x ++ "." ++ m)).isNone then
      if let some req := tr.methods.find? (·.name == m) then
        copyDefaults r (tr.name ++ "." ++ m) (x ++ "." ++ m) req.params [("Self", .type (.struct x))]
    return args
  let some k := st.viaTrait.lookup call | return args
  let some tr ← sourceStruct? k | return args
  let some req := tr.methods.find? (·.name == m) | return args
  let sd := ((← get).structs.lookup x).bind fun (s, _) => st.source.structs.find? (·.name == s)
  let own := ((sd.bind fun sd => sd.methods.find? (·.name == m)).getD req).params.map (·.name)
  let receiver := !tr.statics.contains m
  filledFrom r tr req [("Self", .type (.struct x))] (if receiver then own.drop 1 else own) receiver args

/-- The name by which a call of the method `m` of `p`, a value of the type that
`ty` finds, runs the method that the trait of a type parameter asks for
(`viaMethod`), where the struct has a static one of that name and another. -/
def viaTraitName (r : Reader) (p : Place) (m : Name) (ty : M (Option Ty)) : M (Option Name) := do
  let st ← get
  if st.checking || !mixesStatic st.source m then return none
  let some k := st.viaTrait.lookup s!"{st.current} {Print.placeText p}.{m}" | return none
  let some (.struct x) ← ty | return none
  callMethod r none m
  pure (some (viaMethod [(x, k)] m))

end MojoGrimoire.Comptime
