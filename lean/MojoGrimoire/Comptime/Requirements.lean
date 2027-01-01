import MojoGrimoire.Comptime.Conformance
import MojoGrimoire.Comptime.Declaration
import MojoGrimoire.Comptime.OpenFunctions

/-!
What a struct owes the traits of its head beyond plain methods (#2057): a
value for each `comptime` member, and a method for each requirement whose
signature holds compile-time code.

A member of a struct must fit the type that the trait gives it. A method with
parameters in brackets meets a requirement when it has the same ones: as many,
in the same order, each a type with the same traits or a value of the same type
(`tests/sweep/associated-types/README.md`,
`tests/sweep/generic-methods/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type that `Self` is in the trait `k`: one of which only the trait is
known. -/
def selfOf (k : Name) : Name := archetypeName k "Self"

/-- The traits of the bounds `ks` with those that they inherit, in the program
`p`, by which two bounds are the same. -/
def boundSet (p : Program) (ks : List Name) : List Name :=
  let all := ks.flatMap fun k => ((traitsIn p 100 (.place (.var k))).getD [k]).flatMap (traitAndParents p)
  let all := if all.contains "Comparable" then "Equatable" :: all else all
  ((if all.contains "Copyable" then "Movable" :: all else all).filter (· != "AnyType")).eraseDups

/-- Whether the value `v` of the type `t` is one of the type `u`: a literal
converts to it. -/
def valueFits (r : Reader) (sc : Scope) (u : Ty) (v : Expr) (t : Ty) : M Bool := do
  if settledTy t == u || (t == .unknown && u matches .fn ..) then return true
  if (literalType? v).isNone then return false
  pure ((r.meaning sc u v).run (← get) matches .ok (.value .., _))

/-- Whether the trait `tr` fixes its member `c`, which has a value and no type,
for each struct: the value `m` that the struct `sd` gives it must then be the
trait's, and otherwise only of its type. -/
def fitsValue (r : Reader) (sc : Scope) (tr : Name) (c : CtConst) (m : Meaning) : M Bool := do
  let some known ← memberOf (.struct (selfOf tr)) c.name | return true
  let some given ← constantOf (some tr) s!"{sc.within.name}~{tr}." sc.names c.name | return true
  let given ← force r sc given
  -- A trait whose parents disagree about the member still fixes its own value.
  let known := match ← force r sc known with
    | .value (.call f []) t => if f.startsWith "$error" then given else .value (.call f []) t
    | known => known
  let out := (← get).out
  match known, given, m with
  | .type (.struct a), .type g, .type t =>
    match out.structs.find? fun sd => sd.name == a && sd.archetype with
    | some sd => pure (sd.conformances.all ((← get).meetsHere t))
    | none => pure (t == g)
  | .type _, .type g, .type t => pure (t == g)
  | .value e _, .value g u, .value v t =>
    if (literalType? e).isSome then pure (literalType? v == literalType? g && settledTy t == settledTy u)
    else valueFits r sc (settledTy u) v t
  | .family .., _, _ | _, .family .., _ => pure true
  | _, _, _ => pure false

/-- Whether the value `m` that a struct gives its member `own`, or that a trait
gives it, fits the member `c` of the trait `tr`, where `sc` is the scope of the
struct. -/
def fitsMember (r : Reader) (sc : Scope) (tr : Name) (c : CtConst) (own : Option CtConst) (m : Meaning) :
    M Bool := do
  let st ← get
  if !c.sig.params.isEmpty then return true
  match memberBounds st.source c, m with
  | some ks, .type t =>
    -- A bound that the struct writes itself must be as strong.
    let mine := boundSet st.source ((own.bind (memberBounds st.source)).getD ks)
    if !(boundSet st.source ks).all mine.contains then return false
    ks.allM fun k => do
      if !st.givers.isEmpty && (← get).meetsHere t k then return true
      pure (proved? (withParents st sc.facts) (claimOf (← get).table (← conforms t [k])) == some true)
  | some _, _ => pure false
  | none, m =>
    if c.ty == .unknown then return ← fitsValue r sc tr c m
    let t ← r.ty sc c.ty
    match m, own.any (·.ty != .unknown) with
    | .value v u, false => valueFits r sc t v u
    | .value _ u, true => pure (settledTy u == t)
    | _, _ => pure false

/-- Checks the struct `sd` against the `comptime` members that the traits
`traits` ask for: each needs a value that fits, its own or one that a single
trait gives it. That two traits give it one is found where the struct stands, and
what does not fit after the types of the program. -/
def declaredMembers (r : Reader) (sd : StructDecl) (traits : List StructDecl) : M Unit := do
  let { source, cut, .. } ← get
  let self := Ty.struct sd.name
  let sc : Scope := { names := [("Self", .type self)], within := declScope sd.name, static := true }
  let params := (((← get).structs.lookup sd.name).map (·.2)).getD []
  let mine (k : Name) := source.constants.find? fun c => c.owner == some sd.name && (c.name.splitOn ", ").contains k
  let mut unmet : List CheckError := []
  for tr in traits do
    for c in source.constants do
      if c.owner == some tr.name then
        let wrong : CheckError := .traitConformance sd.name tr.name
        let own := mine c.name
        let givers := traits.filter fun q => source.constants.any fun d =>
          d.owner == some q.name && d.name == c.name && d.value.isSome
        if own.isNone && (params.lookup c.name).isNone && givers.length > 1 then addError wrong
        else if !cut then
          match ← memberOf self c.name with
          | none => unmet := unmet ++ [wrong]
          | some m =>
            let around ← takeExtra
            let fits ← caught (do fitsMember r sc tr.name c own (← force r sc m)) fun _ => pure true
            let _ ← takeExtra
            around.forM addExtra
            unless fits do unmet := unmet ++ [wrong]
  declareChecks sd.name (.twice sd.name)
  unmet.forM addError

/-- The parameters in brackets of a requirement with the signature `sig`, by
their names there, as those of the method `o`, if it has the same ones. -/
def pairedParams (p : Program) (sig : CtSig) (o : Own) : Option (List (Name × Meaning)) := do
  guard (sig.params.length == o.sig.params.length && o.sig.claims.isEmpty)
  let same (a b : CtParam) : Bool :=
    let (s, t) := (boundSet p a.bounds, boundSet p b.bounds)
    a.ty == b.ty && s.all t.contains && t.all s.contains && (a.kind == .variadic) == (b.kind == .variadic)
  guard ((sig.params.zip o.sig.params).all fun (a, b) => same a b)
  pure ((sig.params.map (·.name)).zip (o.params.map (·.2)))

/-- The decorators that the program that is checked starts with, where `funs` are its functions: all of the constants, the
heads of extensions and the traits. Of a member of an extension they tell this one, which a constant above the turn of
the member asks for. -/
def startingDecorators (source : Program) (funs : List Own) : List (Name × List Decorator) :=
  let made (k : Name) : Name := ((funs.zipIdx.find? (·.1.markerKey == k)).map fun (o, i) =>
    overloadName o.name ((funs.take i).countP (·.name == o.name))).getD k
  source.decorators.filterMap fun (k, ds) =>
    if k.startsWith constantKeyStart || ds.any (·.name == extendsDecorator) || source.structs.any fun sd => sd.trait && sd.name == k then
      some (k, ds)
    else (ds.find? (·.name == extensionDecorator)).map fun d => (made k, [d])

/-- Whether the method `o` of the struct `sd`, `fd` in the program, meets the requirement `req`, number `k` of the
trait `tr`, with the signature `sig` in brackets, which holds compile-time code. -/
def meetsRequirement (r : Reader) (sd tr : StructDecl) (req : FunDecl) (k : Nat) (sig : CtSig) (o : Own) (fd : FunDecl) : M Bool := do
  if o.source.name != req.name then return false
  let some params := pairedParams (← get).source sig o | return false
  caught (do
    let want ← stub r (params ++ [("Self", .type (.struct sd.name))]) (FunDecl.renameStruct tr.name "Self" req)
    -- `comptime Value = StaticString` gives the name, and a signature the type.
    let source := (← get).source
    let named (fd : FunDecl) := { FunDecl.bindNames source fd with body := [] }
    pure (fitsRequirement source tr.name sd.name (named { want with name := nthName tr req.name k })
      (named { fd with name := (o.markerKey.drop (sd.name.length + 1)).toString }))) fun _ => pure true

/-- Notes which of several methods of the struct `sd` of one name, `ms`, which are `made` in the program, meets each
requirement with compile-time code of the traits `traits`: a call through the trait runs it. -/
def noteMet (r : Reader) (sd made : StructDecl) (ms : List Own) (traits : List StructDecl) : M Unit := do
  let source := (← get).source
  for tr in traits do
    for (req, k, sig) in openMethods source tr do
      if sd.methods.countP (·.name == req.name) < 2 then continue
      let around ← takeExtra
      let fitting ← (ms.zip made.methods).zipIdx.filterM fun ((o, fd), _) => meetsRequirement r sd tr req k sig o fd
      let _ ← takeExtra
      around.forM addExtra
      if let some (_, j) := (fitting.find? (source.isWitness ·.1.1.markerKey)) <|> fitting.head? then
        modify fun st => { st with met := ((sd.name, tr.name, k), j) :: st.met }

/-- Checks the struct `sd`, whose methods are `ms`, against the requirements of
the traits `traits` whose signatures hold compile-time code. -/
def declaredRequirements (r : Reader) (sd : StructDecl) (ms : List Own) (traits : List StructDecl) : M Unit := do
  let source := (← get).source
  let some made := findStruct (← get).out sd.name | return
  for tr in traits do
    for (req, k, sig) in openMethods source tr do
      unless tr.requires req do continue
      let fits ← (ms.zip made.methods).anyM fun (o, fd) => meetsRequirement r sd tr req k sig o fd
      unless fits do addLate sd (.traitConformance sd.name tr.name)
  noteMet r sd made ms (traits ++ (source.extensionsOf sd.name).flatMap (givenDecls source sd))
  let self := [("Self", Meaning.type (.struct sd.name))]
  for k in made.conformances do
    if isOpenFunction k || ((← get).openTypes.lookup k).isSome then
      let k ← openType r { names := self, within := declScope sd.name, static := true } k
      unless ← meetsOpen r (.struct sd.name) k do addLate sd (.traitConformance sd.name k)

/-- What the member `c` of the trait `tr` asks for: a type, a value of a type,
or, when the type fixes the value, that value. -/
def memberKind (r : Reader) (tr : Name) (c : CtConst) : M (Option Meaning) := do
  if (memberBounds (← get).source c).isSome then return some (.traits [])
  let sc : Scope := { names := [("Self", .type (.struct (selfOf tr)))], within := declScope tr, static := true }
  if c.ty != .unknown then return some (.value (.bool true) (← r.ty sc c.ty))
  let some m ← constantOf (some tr) (tr ++ ".") sc.names c.name | return none
  match ← force r sc m with
  | .type (.struct x) => pure (some (if isArchetype (← get).out x then .traits [] else .type (.struct x)))
  | .value e t => pure (some (.value ((literalType? e).elim (.bool true) fun _ => e) t))
  | m => pure (some m)

/-- The members that two of the traits `ts` declare with different types: the
value of a constant without a type is one. -/
def clashingMembers (r : Reader) (ts : List StructDecl) : M (List Name) := do
  let source := (← get).source
  let all := ts.flatMap fun tr => (source.constants.filter fun c => c.owner == some tr.name && c.sig.params.isEmpty).map (tr.name, ·)
  let shown (tr : Name) (c : CtConst) : M (Option String) := do
    let m ← memberKind r tr c
    let table := (← get).table
    pure <| m.map fun
      | .value e t => meaningText table (.value e t) ++ " : " ++ Print.tyText (settledTy t)
      | m => meaningText table m
  let twice := (all.map (·.2.name)).eraseDups.filter fun k => (all.countP (·.2.name == k)) > 1
  twice.filterM fun k => do
    let kinds ← (all.filter (·.2.name == k)).mapM fun (tr, c) => shown tr c
    pure (kinds.any (· != kinds.head?.join))

/-- How often the name `x` stands in the text `s` of declarations. -/
def timesNamed (s : String) (x : Name) : Nat :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).countP (· == x)

/-- Checks the type parameters of the signature `sig` of `decl`:
two traits of one may not declare a member with different types. That
counts once something names the parameter, `named`. It comes after all other
errors. -/
def declaredBounds (r : Reader) (decl : Name) (sig : CtSig) (named : Name → Bool) : M Unit := do
  let source := (← get).source
  for p in sig.params do
    let ks := boundSet source p.bounds
    let clashing ← caught (clashingMembers r (source.structs.filter fun tr => tr.trait && ks.contains tr.name)) fun _ => pure []
    if let k :: _ := clashing then
      if named p.name then modify fun st => { st with late := st.late ++ [⟨decl, .duplicate k⟩] }

/-- Checks the names of the members of the trait `sd` against those of the traits
`ts` that it inherits: no method has the name of a constant (`repeatedMember`
looks at its own), and all of them declare a constant with one type. The error of
the second kind comes after all others. -/
def declaredNames (r : Reader) (sd : StructDecl) (ts : List StructDecl) : M Unit := do
  let source := (← get).source
  let membersOf (k : Name) := source.constants.filter (·.owner == some k)
  if let some fd := sd.methods.find? fun fd => ts.any fun tr => (membersOf tr.name).any (·.name == fd.name) then
    addError (.duplicate fd.name)
  let methods := ts.flatMap (·.methods.map (·.name))
  if let some c := (membersOf sd.name).find? (methods.contains ·.name) then addError (.duplicate c.name)
  declareChecks sd.name (.twice sd.name)
  (← clashingMembers r (sd :: ts)).forM (addLate sd <| .duplicate ·)

end MojoGrimoire.Comptime
