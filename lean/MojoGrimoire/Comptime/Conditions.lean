import MojoGrimoire.Comptime.Names

/-!
Conformances and methods that exist only where a condition holds (#1945).

`struct B[X](K where c)` is, for each set of parameters, the struct written out
for them, which conforms to `K` when `c` holds. So the struct of the program
that `B[...]` becomes has the traits whose condition is true and the methods
whose `where` is not false. In a body that is checked for all values of its
parameters `c` may be unknown: then the struct has the trait only where a claim
gives it (`tests/sweep/conditional-conformance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the condition `c` holds in the scope `sc`, if that is known, the
claim that it makes, and what it is read as. -/
def told (r : Reader) (sc : Scope) (c : Expr) : M (Option Bool × Claim × Expr) := do
  let sc := { sc with static := true }
  let e ← caught (r.expr sc c) fun why => do pure (.call (← marked why) [])
  if (← get).checking then
    if (markIn? [e]).isSome then return (none, .fact "an error", e)
    let claim := claimOf (← get).table e
    return (proved? sc.facts claim, claim, e)
  let .value v _ ← r.meaning sc .bool e | reject sc (.typeMismatch .bool .unknown)
  let b := match v with
    | .call "Bool" [v] | v => (plainNorm v).truth?
  pure (b, .truth (b.getD false), v)

/-- The claims `cs` with those that they give of the parents of a trait: a type
parameter that has the trait `L(K)` has `K`. -/
def withParents (st : State) (cs : List Claim) : List Claim :=
  let known := knownClaims cs
  known ++ known.flatMap fun c => st.conforms.flatMap fun (a, k, d, _) =>
    if c == d && isArchetype st.out a then
      let ks := traitAndParents st.source k
      let ks := if ks.contains "Copyable" then ks ++ ["Movable"] else ks
      (ks.filter (· != k)).map (.fact s!"conforms_to({a}, {·})") else []

/-- The traits that the struct `sd` has only under a condition, each with it. A
condition for a trait is one for those that it inherits, but for the traits
that the struct names itself. -/
def conditionsOf (p : Program) (sd : StructDecl) : List (Name × Expr) :=
  let own := ((signature? p sd.name).getD {}).conditions.eraseDups
  let named (k : Name) := own.any (·.1 == k) || (sd.conformances.flatMap (traitAndParents p)).contains k
  let inherited := own.flatMap fun (k, c) => ((traitAndParents p k).filter (!named ·)).map (·, c)
  own ++ inherited.foldl (fun acc (k, c) => if acc.any (·.1 == k) then acc else acc ++ [(k, c)]) []

/-- The condition after the `where` of the method of index `k` of the struct
`sd`, if it has one and no parameters in brackets. -/
def whereOf (p : Program) (sd : StructDecl) (k : Nat) : Option Expr := do
  let fd ← sd.methods[k]?
  let sig ← signature? p (signatureKey (some sd.name) fd.name ((sd.methods.take k).countP (·.name == fd.name)))
  guard sig.params.isEmpty
  sig.claims.head?

/-- The mark among the conformances of a struct that does not conform to the
trait `k`, which it otherwise would. -/
def denied (k : Name) : Name := "not " ++ k

/-- The struct `sd` with the traits `ks` too, without what says that it lacks
them. -/
def withTraits (sd : StructDecl) (ks : List Name) : StructDecl :=
  let copying := if ks.contains "ImplicitlyCopyable" || ks.contains "TrivialRegisterPassable" then .implicit
    else if ks.contains "Copyable" && sd.copying == .none then .explicit else sd.copying
  { sd with copying, conformances := sd.conformances.filter (fun k => !(ks.map denied).contains k) ++ ks }

/-- The methods that a struct gets from the trait `k` without writing them. -/
def givenBy (p : Program) (k : Name) : List Name := match k with
  | "Copyable" | "ImplicitlyCopyable" => ["copy"]
  | "Defaultable" => ["__init__"]
  | "Equatable" => ["__eq__", "__ne__"]
  | k => (p.structs.filter fun tr => tr.trait && tr.name == k).flatMap fun tr =>
      (tr.methods.filter (!tr.requires ·)).map (·.name)

/-- The types that the condition `c` asks `conforms_to` about, up to where its
answer is known. -/
def askedAbout (r : Reader) (sc : Scope) : Expr → M (List Ty)
  | .call "conforms_to" [a, _] => do
    let .type t ← r.meaning sc .unknown a | pure []
    pure [t]
  | .binary op a b => do
    let ts ← askedAbout r sc a
    let decided ← match op with
      | .and => pure ((← told r sc a).1 == some false)
      | .or => pure ((← told r sc a).1 == some true)
      | _ => pure false
    if decided then pure ts else pure (ts ++ (← askedAbout r sc b))
  | .unary _ a => askedAbout r sc a
  | _ => pure []

/-- Notes that the part `part` of a declaration of the struct `x`, its traits or a
method, needs what the structs in the types `ts` hold: whether a type conforms to a
trait is asked of the whole type. -/
def noteAsked (x : Name) (part : Site × Name) (ts : List Ty) : M Unit := do
  let st ← get
  let asked := ((ts.flatMap Ty.structNames).eraseDups).filter fun s =>
    s != x && (findStruct st.out s).any fun sd => !sd.archetype && !sd.trait
  for s in asked do
    let (f, _) ← declareCheck "" (.member s 0) []
    modify fun st => { st with checks := { st.checks with
      needed := st.checks.needed ++ [(part, [f])] } }

/-- The default methods that the traits `ts` give the struct `sd`, of which only the
methods `own` are there: each that none of these stands for, which is one with the
same name and parameters. -/
def givenDefaults (p : Program) (sd : StructDecl) (own : List FunDecl) (ts : List StructDecl) : List FunDecl :=
  let sd := { sd with name := "Self" }
  let same (a b : FunDecl) := a.name == b.name && a.params.length == b.params.length &&
    (a.params.zip b.params).all fun (x, y) => x.name == "self" && y.name == "self" || typeIn p sd x.ty == typeIn p sd y.ty
  ts.foldl (init := []) fun taken tr => taken ++ (tr.methods.filter (!tr.requires ·)).filterMap fun fd =>
    let fd := FunDecl.renameStruct tr.name sd.name fd
    if (own ++ taken).any (same fd) then none else some fd

/-- The declaration `sd` as that of the struct `x` of the program, whose
parameters are `params`: with the traits whose condition holds, and with the
methods that these give it. A condition that is not known is recorded with the
claim that it makes. -/
def conditioned (r : Reader) (x : Name) (sd : StructDecl) (params : List (Name × Meaning)) : M StructDecl := do
  let source := (← get).source
  if (← get).checking && !sd.conformances.isEmpty then
    let twice ← ambiguousDefaults sd
    modify fun st => { st with missing := twice.map (fun m => (x, m, .ambiguousCall m)) ++ st.missing }
  let conditions := conditionsOf source sd
  let withWhere := (List.range sd.methods.length).filterMap fun k => (whereOf source sd k).map (k, ·)
  if conditions.isEmpty && withWhere.isEmpty then return sd
  let mut has : List Name := []
  let mut lacks : List Name := []
  for (k, c) in conditions do
    let sc : Scope := { names := params, within := declScope x }
    let (b, claim, e) ← told r sc c
    if (← get).checking then noteAsked x (.fields x, traitsPart) (← askedAbout r sc c)
    if b == some true then has := has ++ [k] else
      let error (m : Name) : CheckError :=
        if b == some false then .violatedConstraint (.struct m) "where" else .unprovenConstraint m
      modify fun st => { st with missing := (givenBy source k).map (fun m => (x, m, error m)) ++ st.missing }
      if k == "Movable" || k == "Deinitable" then lacks := lacks ++ [denied k]
      -- A condition that is false holds where the claims contradict each other.
      if b.isNone || (← get).checking then modify fun st => { st with conforms := (x, k, claim, e) :: st.conforms }
  let done := withTraits { sd with conformances := sd.conformances ++ lacks } has
  let ts := conformedTraits source done
  -- A default method that a trait gives answers the calls for a method like it with a condition.
  let stands (fd : FunDecl) : Bool :=
    (givenDefaults source done [fd] ts).length < (givenDefaults source done [] ts).length
  let mut dropped : List Nat := []
  for (k, c) in withWhere do
    let some fd := sd.methods[k]? | pure ()
    let sc : Scope := { names := [("Self", .type (.struct x))], within := declScope x }
    let (b, claim, _) ← atMembers (told r sc c)
    let error : CheckError := if b == some false then .violatedConstraint (.struct fd.name) "where" else .unprovenConstraint fd.name
    if b != some true && !stands fd then modify fun st => { st with missing := (x, fd.name, error) :: st.missing }
    if b == some false then dropped := dropped ++ [k] else
      if b.isNone && !stands fd then modify fun st => { st with waiting := (x, fd.name, claim) :: st.waiting }
      let same := (sd.methods.zipIdx.filter fun (gd, j) => j != k && !dropped.contains j && gd.name == fd.name &&
        gd.params.map (·.ty) == fd.params.map (·.ty) && (j < k || (whereOf source sd j).isNone))
      let name := if same.isEmpty then fd.name else s!"{fd.name}__w{k}"
      modify fun st => { st with keptMethods := ((x, k), name) :: st.keptMethods }
      if (← get).checking then noteAsked x (.fields x, wherePart name) (← askedAbout r sc c)
  let checking := (← get).checking
  -- What the traits give, in place of what is not there or beside a method of its name.
  let (without, present) := sd.methods.zipIdx.partition fun (_, k) => dropped.contains k
  let present := present.map (·.1)
  let named (fd : FunDecl) : Bool := present.any (·.name == fd.name) || without.any fun (gd, _) => gd.name == fd.name && stands gd
  let taken := (givenDefaults source done present ts).filter fun fd => !checking || named fd
  if checking && taken.isEmpty then return done
  let statics := staticNames (sd.withStatics ++ taken.map fun fd => (fd, ts.any (givesStatic · "Self" fd)))
  let done := { done with methods := sd.methods ++ taken, statics := (sd.statics ++ statics).eraseDups }
  modify fun st => { st with decls := (x, done) :: st.decls }
  pure done

/-- The name in the program for the default values and the markers that the method `key` of the struct `sd` has as
written, where `x` is that struct. `methods` are those that stand in `x`, each by its place in `sd`. One that
is left out, or has parameters in brackets, does not count among those of its name. -/
def installedKey (st : State) (x : Name) (sd : StructDecl) (methods : List (FunDecl × Nat)) (key : Name) : Name :=
  let named := methods.map fun (fd, k) => (sd.name ++ "." ++ overloadName fd.name ((sd.methods.take k).countP (fun (gd : FunDecl) => gd.name == fd.name)),
    (st.keptMethods.lookup (x, k)).getD fd.name)
  match named.findIdx? (·.1 == key) with
  | some i =>
    let m := ((named[i]?).map (·.2)).getD ""
    x ++ "." ++ overloadName m ((named.take i).countP (·.2 == m))
  | none => x ++ (key.drop sd.name.length).toString

/-- The declaration of the struct `x` of the program, which is the struct `s` as
written, with what its conditions give it. -/
def instanceDecl? (x s : Name) : M (Option StructDecl) := do
  match (← get).decls.lookup x with
  | some sd => pure (some sd)
  | none => sourceStruct? s

end MojoGrimoire.Comptime
