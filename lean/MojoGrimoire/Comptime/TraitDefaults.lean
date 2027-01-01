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

/-- Whether some method of the program named `m`, or an initializer, has
parameters in brackets. -/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let last := "." ++ m
  let ends (key : Name) := (key.takeWhile (· != '#')).endsWith last
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- Whether a trait of the program `p` gives a default value to a parameter of
its method `m`. -/
def traitGives (p : Program) (m : Name) : Bool :=
  p.structs.any fun sd => sd.trait && (p.defaults.lookup (sd.name ++ "." ++ m)).isSome

/-- Whether some struct of the program `p` has both a static method `m` and
another one, or two for the same calls, one of them the default of a trait. A call
through a trait runs the one that the trait asks for
(`tests/sweep/static-methods/README.md`, #1819, `tests/sweep/writing/README.md`). -/
def mixesStatic (p : Program) (m : Name) : Bool :=
  p.structs.any fun sd =>
    let ms := sd.methods.filter (·.name == m)
    ms.length > 1 && (sd.statics.any (baseName · == m) || !sd.trait && ms.zipIdx.any fun (fd, k) =>
      (ms.take k).any fun gd => fd.params.length == gd.params.length &&
        (fd.params.zip gd.params).all fun (x, y) => x.ty == y.ty)

/-- Whether a trait of the program `p` asks for the method `m`, and some struct has several of that name (`mixesStatic`), or an
extension gives a type of the library one. A call through the trait runs the one that meets the requirement
(`tests/sweep/defaults/README.md`). -/
def severalMeet (p : Program) (m : Name) : Bool :=
  mixesStatic p m || (p.structs.any (fun sd => !sd.trait && sd.methods.countP (·.name == m) > 1) ||
      !p.mark.isEmpty && p.funs.any fun fd => Core.libraryMember? p.mark fd.name == some m) &&
    p.structs.any fun sd => sd.trait && sd.methods.any (·.name == m)

/-- Whether a value of the type `u` is none that a parameter of the type `t` takes. -/
def isOtherType (u : Option Ty) (t : Ty) : Bool := match u, t with
  | some (.struct _), .num _ | some (.struct _), .bool | some (.struct _), .string | some (.struct _), .list _ => true
  | some (.str _), .num _ | some (.str _), .bool | some (.str _), .list _ => true
  | some .string, .num _ | some .string, .bool | some .string, .list _ => true
  | _, _ => false

/-- The types of the arguments `args` of a call, with names or without. -/
def argumentTypes (sc : Scope) (args : List Expr) : M (List (Option Ty)) := args.mapM fun a => match a with
  | .call f [x] => typeOf sc (if (keywordName? f).isSome then x else a)
  | _ => typeOf sc a

/-- A requirement that a call may be bound to: its trait, its place among the methods there, and its key. -/
structure BoundRequirement where
  trait : StructDecl
  req : FunDecl
  place : Nat
  key : Name

/-- Whether the requirement is of a static method. -/
def BoundRequirement.static (a : BoundRequirement) : Bool := a.trait.staticAt a.place

/-- The requirements of the traits `trs` that a call of the method `m` with `args` of the types `types`, on a type if `onType`, may be bound
to, the best first: those that take the arguments, a static one for a type and another for a value where there is one. -/
def requirementsFor (st : State) (trs : List StructDecl) (m : Name) (onType : Bool) (args : List Expr) (types : List (Option Ty)) :
    List BoundRequirement :=
  let all := trs.flatMap fun tr => (tr.methods.zipIdx.filter (·.1.name == m)).zipIdx.map fun ((req, place), n) =>
    { trait := tr, req, place, key := tr.name ++ "." ++ overloadName m n : BoundRequirement }
  let taken (a : BoundRequirement) : Option (List (Param × Option Nat)) :=
    let fs := formals ((st.source.markers.lookup a.key).getD {}) ((st.source.defaults.lookup a.key).getD []) a.req.params
    let own := if a.static || onType then 0 else 1
    (bindArgs (fs.drop own) (args.map (splitKeyword · |>.1))).toOption.map ((a.req.params.drop own).zip ·)
  let taking := all.filter (taken · |>.isSome)
  let fitting := taking.filter fun a => ((taken a).getD []).all fun (p, i) => !isOtherType (i.bind (types[·]?) |>.join) p.ty
  let taking := if fitting.isEmpty then taking else fitting
  let (alike, others) := (if taking.isEmpty then all else taking).partition (·.static == onType)
  if alike.isEmpty then others else alike

/-- The traits to whose requirements the calls with the text `call` were bound (`State.viaTrait`). -/
def boundTraits (st : State) (call : String) : List StructDecl :=
  ((st.viaTrait.filter (·.1 == call)).map (·.2)).eraseDups.reverse.filterMap fun k => st.source.structs.find? fun sd => sd.trait && sd.name == k

/-- What a call through the traits `traits` of the method `m`, of which the struct `sd` has several, may run where the
struct is `x` in the program (`viaMethod`): what meets the requirements of each. The program does not hold a requirement with
compile-time code (`openMethods`), so for a trait with one, each method is named itself. None if one is not known. -/
def viewsOf? (st : State) (x : Name) (sd : StructDecl) (traits : List StructDecl) (m : Name) : Option (List (Name × Name)) :=
  let own (k : Nat) : Name := (st.keptMethods.lookup (x, k)).getD ((sd.methods[k]?).elim "" (·.name))
  List.flatten <$> traits.mapM fun tr =>
    if !(openMethods st.source tr).any (·.1.name == m) then some [(x, tr.name)] else
      (tr.methods.zipIdx.filter (·.1.name == m)).zipIdx.mapM fun ((req, k), n) => do
        let j ← st.met.lookup (sd.name, tr.name, k) <|> witnessAt? st.source tr sd k
        guard (own j == m)
        let g := overloadName m ((List.range j).countP (own · == m))
        pure (x, metView g (tr.name ++ "." ++ overloadName m n) (req.params.map (·.name)))

/-- Whether one of the arguments `args` of a call of the method `m` has a name, and a trait of the program `p` asks for
such a method: the name is that of the parameter in the trait. -/
def namesForTrait (p : Program) (m : Name) (args : List Expr) : Bool :=
  args.any (fun a => (splitKeyword a).1.isSome) && p.structs.any fun sd => sd.trait && sd.methods.any (·.name == m)

/-- The arguments `args` of a call of a method that the trait `tr` declares as
`req`, with the key `key`, with the values that the trait gives to the parameters left over, where
`names` are in scope. The parameters have the names `own` in the struct. -/
def filledFrom (r : Reader) (key : Name) (req : FunDecl) (names : List (Name × Meaning)) (own : List Name)
    (receiver : Bool) (args : List Expr) : M (List Expr) := do
  let source := (← get).source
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
finds, with those that the trait of a type parameter gives. If `onType`, `p` is the type itself. -/
def withTraitValues (r : Reader) (sc : Scope) (p : Place) (m : Name) (ty : M (Option Ty)) (args : List Expr) (onType : Bool := false) :
    M (List Expr) := do
  noteBoundError p m ty
  let st ← get
  if !traitGives st.source m && !severalMeet st.source m && !namesForTrait st.source m args then return args
  let call := s!"{st.current} {Print.placeText p}.{m}"
  let some (.struct x) ← ty | return args
  let types ← argumentTypes sc args
  if st.checking then
    let some sd := findStruct (← get).out x | return args
    unless sd.archetype do return args
    let asked := requirementsFor st (conformedTraits st.source sd) m onType args types
    let some { trait := tr, .. } := asked.head? | return args
    if fitsTwo st.source sd m args then addExtra (.expr (.call (← marked (.ambiguousCall m)) []))
    modify fun st => { st with viaTrait := (asked.map fun a => (call, a.trait.name)).reverse ++ st.viaTrait }
    if traitGives st.source m && ((← get).out.defaults.lookup (x ++ "." ++ m)).isNone then
      for (req, n) in (tr.methods.filter (·.name == m)).zipIdx do
        copyDefaults r (tr.name ++ "." ++ overloadName m n) (x ++ "." ++ overloadName m n) req.params [("Self", .type (.struct x))]
    return args
  let asked := requirementsFor st (boundTraits st call) m onType args types
  let some { trait := tr, req, place := k, key } := asked.head? | return args
  let receiver := !(onType || tr.staticAt k)
  let sd := ((← get).structs.lookup x).bind fun (s, _) => st.source.structs.find? (·.name == s)
  -- Of several, the call is bound to the one that meets the requirement by the names of the trait (`viaTraitName`).
  let several := sd.any fun sd => sd.methods.countP (·.name == m) > 1
  -- The types of the arguments tell which of two requirements that take them is meant, when the call is bound.
  if several && asked.length > 1 && !(← isOpenMethod m) then return args
  let met := sd.bind fun sd => if several then (st.met.lookup (sd.name, tr.name, k)).or (witnessAt? st.source tr sd k) else none
  let witness := met.or (sd.bind (·.methods.findIdx? (·.name == m)))
  let byTrait := several && !(← isOpenMethod m) && (sd.bind (viewsOf? st x · (boundTraits st call) m)).isSome
  let method := if byTrait then req else ((sd.bind fun sd => witness.bind (sd.methods[·]?))).getD req
  let owner := if byTrait then key else (sd.elim tr.name (·.name)) ++ "." ++
    overloadName m ((sd.bind fun sd => witness.map fun j => (sd.methods.take j).countP (·.name == m)).getD 0)
  let own := if receiver then method.params.drop 1 else method.params
  let given ← filledFrom r key req [("Self", .type (.struct x))] (own.map (·.name)) receiver args
  -- A parameter that the struct takes by its place alone has no name there.
  let kinds := formals ((st.source.markers.lookup owner).getD {}) [] method.params
  let kinds := if receiver then kinds.drop 1 else kinds
  pure (given.zipIdx.map fun (a, j) => match splitKeyword a, kinds[j]? with
    | (some x, v), some k => if k.kind == .positional && k.name == x then v else a
    | _, _ => a)

/-- The type of the receiver `p` of a call: that of the value there, or `p` itself. -/
def receiverTy (r : Reader) (sc : Scope) (p : Place) : M (Option Ty) := do
  match ← r.known sc p with
  | some (.type t) => pure (some t)
  | _ => typeOf sc (.place (← r.place sc p))

/-- The brackets of a call of the method `m` of `p` as the struct of `p` takes them
where `p` is of a type parameter: the trait gives the order of the parameters and
the default values of those left open, and the struct their names. As for
arguments, the default values of the struct count for its own calls alone. -/
def withTraitBrackets (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg) :
    M (List BracketArg) := do
  let st ← get
  let sigOf (sd : StructDecl) : CtSig := (signature? st.source (signatureKey (some sd.name) m 0)).getD {}
  if !st.source.structs.any fun sd => sd.trait && !(sigOf sd).params.isEmpty then return brackets
  let some (.struct x) ← receiverTy r sc p | return brackets
  let call := s!"{st.current} {Print.placeText p}.{m}"
  if st.checking then
    if let some sd := (findStruct st.out x).filter (·.archetype) then
      if let some tr := (conformedTraits st.source sd).find? (·.methods.any (·.name == m)) then
        modify fun st => { st with viaTrait := (call, tr.name) :: st.viaTrait }
    return brackets
  let some k := st.viaTrait.lookup call | return brackets
  let some tr ← sourceStruct? k | return brackets
  let some own ← ((st.structs.lookup (heldStruct x)).map (·.1)).elim (pure none) sourceStruct? | return brackets
  let pairs := (sigOf tr).params.zip (sigOf own).params
  let mut out : List BracketArg := []
  for (a, i) in brackets.zipIdx do
    let pair := if a.1.isNone then pairs[i]? else pairs.find? fun (q, _) => a.1 == some q.name
    let named := pair.filter fun (_, own) => a.1.isSome || own.kind == .inferred
    out := out ++ [(named.elim a.1 fun (_, own) => some own.name, a.2)]
  for (q, own) in pairs.drop (brackets.countP (·.1.isNone)) do
    let some e := q.default | continue
    if brackets.any (·.1 == some q.name) then continue
    match ← r.meaning { names := [("Self", .type (.struct x))], within := declScope tr.name, static := true } .unknown e with
    | .value e _ => out := out ++ [(some own.name, e)]
    | .type t => out := out ++ [(some own.name, typeValue t)]
    | _ => pure ()
  pure out

/-- The name by which a call of the method `m` of `p`, of the type `t` or that type itself, runs the method that the trait of a
type parameter asks for (`viaMethod`), where the struct has several of that name. -/
def viaTraitName (p : Place) (m : Name) (t : Option Ty) : M (Option Name) := do
  let st ← get
  if st.checking || !severalMeet st.source m then return none
  let traits := boundTraits st s!"{st.current} {Print.placeText p}.{m}"
  let some (.struct x) := t | return none
  if traits.isEmpty then return none
  let sd := (st.structs.lookup x).bind fun (s, _) => st.source.structs.find? (·.name == s)
  let some sd := sd.filter (·.methods.countP (·.name == m) > 1) | return none
  pure ((viewsOf? st x sd traits m).map (viaMethod · m))

end MojoGrimoire.Comptime
