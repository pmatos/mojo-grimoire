import MojoGrimoire.Comptime.Program

/-!
What a struct owes the traits of its head, checked once where it is declared.

`struct B[X](K where c)` must have what `K` asks for wherever `c` holds, whether
or not anything uses it. So each condition is taken as known while the
requirements of its trait are looked at (#1945,
`tests/sweep/conditional-conformance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What is known of the condition `c` in the head of the struct `sd`, where the
parameters are unknown values (`told`). -/
def conditionHolds (r : Reader) (sd : StructDecl) (c : Expr) : M (Option Bool × Claim × Expr) := do
  let params := (((← get).structs.lookup sd.name).map (·.2)).getD []
  told r { names := params, within := declScope sd.name } c

/-- Whether a value of the type `t` can be destroyed: the elements of a list and of
an array too, and a value of the type of a parameter when its
bounds say so. -/
def destroyed (prog : Program) : Ty → Bool
  | .struct a => (findStruct prog a).isNone ||
    conformsTo prog (.struct a) "Deinitable" || conformsTo prog (.struct a) "TrivialRegisterPassable"
  | .list t | .array t _ => destroyed prog t
  | _ => true

/-- The traits that the struct `sd` conforms to, those with a condition that may
hold included. -/
def possibleTraits (r : Reader) (sd : StructDecl) : M (List Name × List StructDecl) := do
  let source := (← get).source
  let mut given : List Name := []
  for (k, c) in conditionsOf source sd do
    if (← conditionHolds r sd c).1 != some false then given := given ++ [k]
  let names := sd.conformances ++ given
  pure (boundNames source (source.structs.length + 1) names, conformedTraits source { sd with conformances := names })

/-- Checks the struct `sd` against those of `iterationTraits` that are among its
traits `names`: each needs its constant and its method. The `__next__` of an `Iterator`
raises nothing but `StopIteration`. -/
def declaredIteration (sd : StructDecl) (names : List Name) : M Unit := do
  let source := (← get).source
  for (k, constant, method) in iterationTraits do
    if names.contains k && !(source.constants.any (fun c => c.owner == some sd.name && c.name == constant) &&
        sd.methods.any fun fd => baseName fd.name == method &&
          (k != "Iterator" || fd.raises == .none || fd.error == stopTy source)) then
      addError (.traitConformance sd.name k)

/-- What is wrong with what the cases of the type `sd` hold, in the program
`prog` that is checked, if anything is: a value of the type itself, or one that
cannot die or move (#1810). -/
def heldError (prog : Program) (sd : StructDecl) : Option CheckError := do
  let made ← findStruct prog sd.name
  let held := made.fields.filterMap fun | (f, .list t) => if f.startsWith heldPrefix then some t else none | _ => none
  let bad (what : String) := some (CheckError.invalidCase sd.name what)
  let still : Ty → Bool | .struct a => isArchetype prog a &&
    !["Movable", "Copyable", "TrivialRegisterPassable"].any (conformsTo prog (.struct a)) | _ => false
  if held.contains (.struct sd.name) then some (.recursiveStruct sd.name)
  else if held.any (!destroyed prog ·) then bad "a case that holds a value that cannot die"
  else if held.any still then bad "a case that holds a value that cannot move"
  else none

/-- Checks that each field of the struct `sd` has a type whose values can be
destroyed, unless the struct opts out of `Deinitable` (#2051), and what the cases of a
type with cases hold (`heldError`). -/
def declaredFields (r : Reader) (sd : StructDecl) : M Unit := do
  let { source, out, .. } ← get
  if sd.optsOut "Deinitable" then return
  let some made := findStruct out sd.name | return
  if source.cases.any (·.name == sd.name) then
    if let some e := heldError out sd then return ← addError e
  -- A trait is no type of a field, which is an error of its own.
  let fields := made.fields.filter fun (_, t) => !destroyed out t && !isTraitTy out t
  -- One that ends only under a condition has fields that end where it holds.
  -- The body of a destructor knows only its own `where`.
  let bare := made.deinit.isSome && (signature? source (sd.name ++ ".__deinit__")).all (·.claims.isEmpty)
  let undestroyed ← match if bare then none else (conditionsOf source sd).lookup "Deinitable" with
    | none => pure !fields.isEmpty
    | some c =>
      let (holds, claim, _) ← conditionHolds r sd c
      fields.anyM fun (_, t) => do
        pure (holds != some false &&
          proved? (withParents (← get) [claim]) (claimOf (← get).table (← conforms t ["Deinitable"])) != some true)
  if undestroyed then
    addError (if made.deinit.isSome then .missingExplicitDestruction "self" else .recursiveStruct sd.name)

/-- Whether the struct `sd` of the program `p` has a trait or a method only under
a condition. -/
def hasConditions (p : Program) (sd : StructDecl) : Bool :=
  !(conditionsOf p sd).isEmpty || (List.range sd.methods.length).any fun k => (whereOf p sd k).isSome

/-- The struct `sd` of the program without its traits when it, or the struct that
it is a copy of, has some of them or of its methods only under a condition:
`declaredConformances` checks those. -/
def unconditional (st : State) (sd : StructDecl) : StructDecl :=
  let written := (st.structs.lookup sd.name).bind fun (s, _) => st.source.structs.find? (·.name == s)
  if written.any (hasConditions st.source) then { sd with conformances := [] } else sd

/-- Whether the head of a struct gives each trait one condition, where `claims`
are its traits, each with the claim of its condition: a trait that is named
twice has the same one, and one that another trait of the head inherits has one
that follows from the other's. -/
def headAgrees (st : State) (plain : List Name) (claims : List (Name × Claim)) : Bool :=
  let parents (k : Name) := (traitAndParents st.source k).filter (· != k)
  claims.all fun (k, c) => !plain.contains k && claims.all fun (l, d) =>
    if k == l then c == d
    else if (parents l).contains k then proved? (withParents st [d]) c == some true
    else (parents k).all fun m => !(parents l).contains m || plain.contains m || claims.any (·.1 == m) || c == d

/-- Records the error `e` of the struct `sd`, which comes after those of the
types of the program. -/
def addLate (sd : StructDecl) (e : CheckError) : M Unit :=
  modify fun st => { st with late := st.late ++ [⟨sd.name, e⟩] }

/-- Declares the errors of the methods that two traits give the struct `sd`, where
the struct stands among the bodies of the methods. That of a method which a trait of the
library gives too (`libraryDefaults`) comes after those of the types of the program. -/
def declareDoubles (sd : StructDecl) : M Unit := do
  let (late, errors) := ((← doubleDefaults sd).map (·.2)).partition fun
    | .traitConformance _ k => libraryDefaults.any (·.1 == k)
    | _ => false
  late.forM (addLate sd)
  if errors.isEmpty then return
  let before ← takeExtra
  errors.forM addError
  declareChecks sd.name (.member sd.name 0)
  before.forM addExtra

/-- Checks the struct `sd` against the traits of its head, those with a
condition where it holds: a copy that the language writes needs every field to be
copyable, and each method that a trait has must be met by one method of the
struct whose `where` is proved, or by none, if the trait gives it. A method of an extension counts for a trait that
an extension gives alone. -/
def declaredConformances (r : Reader) (sd : StructDecl) : M Unit := do
  let source := (← get).source
  let conditions := (((signature? source sd.name).getD {}).conditions).eraseDups
  let whole := conditionsOf source sd
  if !hasConditions source sd then return
  let mut claims : List (Name × Claim) := []
  for (k, c) in conditions do
    if let .error e := checkTraitNames source { sd with conformances := [k] } then addError e
    caught (do
      let (_, _, e) ← conditionHolds r sd c
      addExtra (.ifElse e [.pass] [])) addError
    claims := claims ++ [(k, (← conditionHolds r sd c).2.1)]
  unless headAgrees (← get) sd.conformances claims do addLate sd (.traitConformance sd.name (conditions.head?.elim "" (·.1)))
  let some made := findStruct (← get).out sd.name | return
  let mut given : List (Name × FunDecl × Claim) := []
  let origins := source.methodOrigins sd
  for (k, c) in sd.conformances.map (·, none) ++ whole.map fun (k, c) => (k, some c) do
    let (holds, claim) ← match c with
      | some c => do let (b, claim, _) ← conditionHolds r sd c; pure (b, claim)
      | none => pure (some true, .truth true)
    if holds == some false then continue
    if c.isSome && (k == "Copyable" || k == "ImplicitlyCopyable") && sd.copyInit.isNone then
      for (f, t) in made.fields do
        let e ← conforms t [k]
        if proved? (withParents (← get) [claim]) (claimOf (← get).table e) != some true then
          addLate sd (.uncopyableField sd.name f t)
          break
    let out := (← get).out
    for tr in (if c.isSome then [k] else traitAndParents source k).filterMap (findStruct out ·) do
      for req in tr.methods do
        let mut left : List Bool := []
        for ((fd, own), i) in (made.methods.zip (← asDeclared sd).methods).zipIdx do
          if (origins[i]?.join.isNone || source.isGiven sd.name k) &&
              fitsRequirement out tr.name sd.name req { fd with name := own.name } &&
              tr.statics.contains req.name == sd.statics.contains own.name then
            match whereOf source sd i with
            | none => left := left ++ [true]
            | some c =>
              let sc : Scope := { names := [("Self", .type (.struct sd.name))], within := declScope sd.name, facts := withParents (← get) [claim] }
              match (← told r sc c).1 with
              | some false => pure ()
              | b => left := left ++ [b == some true]
        unless left == [true] || (left.isEmpty && !tr.requires req) do
          addLate sd (.traitConformance sd.name tr.name)
        -- Two traits may not give the same method where both hold.
        if left.isEmpty then
          let related (a b : Name) := (traitAndParents source a).contains b || (traitAndParents source b).contains a
          if given.any fun (l, fd, d) => !related l tr.name && fd.name == req.name &&
              (fd.params.drop 1).map (·.ty) == (req.params.drop 1).map (·.ty) && proved? [claim] d != some false then
            addLate sd (.traitConformance sd.name tr.name)
          given := (tr.name, req, claim) :: given

end MojoGrimoire.Comptime
