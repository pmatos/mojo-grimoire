import MojoGrimoire.Comptime.BoundedType
import MojoGrimoire.Comptime.DefaultMethods

/-!
What the traits that bound a type parameter promise of it (#2057): the methods
that generic code can call, and the members that it can name.

Several traits may promise a method or a member of one name. Generic code then
has what all of them say of the member; methods that differ, and members of
different types, are errors where they are used
(`tests/sweep/associated-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A method that a trait gives a type parameter: the trait, the method with the
type parameter as `Self`, its signature in brackets, and whether it is static. -/
structure Offered where
  trait : StructDecl
  source : FunDecl
  sig : CtSig
  static : Bool

/-- The type `t` in the trait `tr`, whose members are those of the trait that
declares them. -/
def ownedType (p : Program) (tr : StructDecl) (t : Ty) : Ty :=
  Ty.substStructs ((Ty.structNames t).filterMap fun s => do
    let [_, x] := s.splitOn "Self." | none
    let owner ← (tr :: conformedTraits p tr).find? fun q => p.constants.any fun c => c.owner == some q.name && c.name == x
    return (s, .struct s!"{owner.name}.{x}")) t

/-- Whether the methods `a` and `b`, which calls of the type parameter `sd` with
the same arguments fit, are one: they have the same result and parameters. A
member with a known type is that type in a parameter, but not in a result. -/
def Offered.agree (p : Program) (sd : StructDecl) (a b : Offered) : Bool :=
  let owned (o : Offered) (t : Ty) := ownedType p o.trait (Ty.renameStruct "Self" sd.name t)
  let types (o : Offered) := (owned o o.source.result, o.source.params.map fun q => owned o (settledType p sd q.ty))
  types a == types b && a.sig.params.map (fun q => (q.name, q.bounds)) == b.sig.params.map (fun q => (q.name, q.bounds))

/-- Gives the type parameter with the declaration `sd` in the program the
methods of its bounds whose signatures hold compile-time code: it stands among
the declarations as written, and a method of it is read when something calls
it, as that of a struct is. Of two methods for the same calls the first is
there, if they agree; else each call of that name is ambiguous
(`tests/sweep/trait-inheritance/README.md`). One that has some of them already keeps
those, in their order, before the others. -/
def writeBounds (sd : StructDecl) : M Unit := do
  let st ← get
  let p := st.source
  let all : List Offered := (conformedTraits p sd).flatMap fun tr => tr.methods.zipIdx.map fun (fd, k) =>
    ⟨tr, FunDecl.renameStruct tr.name sd.name fd, (signature? p (methodKey tr k)).getD {}, tr.staticAt k⟩
  let same (a b : Offered) := a.static == b.static && sameCall p sd a.source b.source a.sig b.sig
  -- A trait knows of a type only what it says itself.
  let known (o : Offered) : FunDecl := { o.source with params := o.source.params.map fun q => { q with ty := settledType p o.trait q.ty } }
  let clash (a b : Offered) := same a b && sameCall { p with constants := [] } sd (known a) (known b) a.sig b.sig && !Offered.agree p sd a b
  let clashing := (all.zipIdx.filter fun (m, k) => (all.take k).any (clash · m)).map (·.1.source.name)
  let sole := clashing.eraseDups.filter fun x =>
    let ms := all.filter (·.source.name == x)
    ms.all fun m => ms.all (same m)
  let kept := all.foldl (fun acc m => if sole.contains m.source.name || acc.any (same · m) then acc else acc ++ [m]) []
  let ms := (kept.filter fun m => !plainSignature m.source || m.sig != {} || namesConstant p m.source)
  let left (fd : FunDecl) (static : Bool) := !sole.contains fd.name && !ms.any fun m => m.static == static && sameCall p sd fd m.source {} m.sig
  let structs := st.out.structs.map fun s => if s.name != sd.name then s else
    let kept := s.withStatics.filter fun (fd, static) => left fd static
    { s with methods := kept.map (·.1), statics := staticNames kept }
  let st := { st with out := { st.out with structs }, missing := sole.map (fun x => (sd.name, x, CheckError.ambiguousCall x)) ++ st.missing }
  if ms.isEmpty then set st; return
  let held := p.structs.find? (·.name == sd.name)
  let start := { held.getD { sd with methods := [], statics := [] } with conformances := sd.conformances }
  let new := ms.filter fun m => !start.withStatics.zipIdx.any fun ((gd, static), k) =>
    m.static == static && sameCall p sd m.source gd m.sig ((signature? p (methodKey start k)).getD {})
  let (p, own) := takingMethods p start (new.map fun m => (m.trait, { m.source with body := stubBody }, m.sig))
  let later := own.methods.zipIdx.filter fun ((_, k) : FunDecl × Nat) =>
    k ≥ start.methods.length && (signature? p (methodKey own k)).isNone
  let noted := if held.isNone then p.structs ++ [own] else p.structs.map fun s => if s.name == own.name then own else s
  -- What a function type with parameters says of its call holds of the type parameter too (#2504).
  let typed : List (Name × List (Name × Meaning)) := (conformedTraits p sd).filterMap fun tr =>
    (st.openTypes.lookup tr.name).map fun (_, _, _, names) => (tr.name ++ ".__call__", names)
  let around : List (Name × Meaning) := typed.flatMap Prod.snd
  -- A method with parameters in brackets has the default values that its trait gives.
  let given : List (Name × Name) := new.zipIdx.filterMap fun (m, j) => do
    let (tr, fd) := (m.trait, m.source)
    guard (m.sig != {} && fd.name != "__call__")
    let k ← (tr.methods.filter (·.name == fd.name)).findIdx? fun gd => (FunDecl.renameStruct tr.name sd.name gd).params == fd.params
    let before := ((start.methods ++ (new.take j).map (·.source)).countP (·.name == fd.name))
    some (tr.name ++ "." ++ overloadName fd.name k, sd.name ++ "." ++ overloadName fd.name before)
  let copied {α : Type} (table : List (Name × α)) : List (Name × α) :=
    (typed.map (·.1, sd.name ++ ".__call__") ++ given).filterMap fun (key, own) => (table.lookup key).map (own, ·)
  set { st with
    envs := if typed.isEmpty then st.envs else (sd.name, { names := around }) :: st.envs
    source := { p with structs := noted, defaults := p.defaults ++ copied p.defaults, markers := p.markers ++ copied p.markers }
    structs := (sd.name, sd.name, []) :: st.structs
    instances := (sd.name ++ "[]", sd.name) :: st.instances
    uncalled := later.map (fun ((fd, k) : FunDecl × Nat) => (sd.name, fd.name, k)) ++ st.uncalled }

/-- The bounds that what the method `m` of the type parameter with the declaration
`sd` gives has not, where that is a member `E` of it: those of `sd.E` that
neither the trait of the method nor a parent of it asks for
(`tests/sweep/associated-types/README.md`). -/
def hiddenBounds (p : Program) (sd : StructDecl) (m : Name) : List Name := Option.getD (dflt := []) do
  let tr ← (conformedTraits p sd).find? (·.methods.any (·.name == m))
  let t ← match (← tr.methods.find? (·.name == m)).result with
    | .struct t | .list (.struct t) => some t
    | _ => none
  let [_, x] := t.splitOn "Self." | none
  let bounds (ts : List StructDecl) := boundNames p (p.structs.length + 1) <| List.flatten <|
    (p.constants.filter fun c => c.name == x && ts.any fun q => c.owner == some q.name).filterMap (memberBounds p)
  let known := (bounds (tr :: conformedTraits p tr)).flatMap (traitAndParents p)
  pure ((bounds (conformedTraits p sd)).filter (!known.contains ·))

/-- Declares the type parameter `t` of `g` with the bounds `bs`, of which only
these are known, and gives its declaration. -/
def declareBounded (g t : Name) (bs : List Name) : M StructDecl := do
  let st ← get
  let sd := boundedType st.out g t bs
  set { st with out := { st.out with
    markers := st.out.markers ++ boundMarkers st.out sd, structs := st.out.structs ++ [sd] } }
  writeBounds sd
  pure sd

/-- The callee that stands for the value of a member that a trait asks for: the
names of the type parameter and of the member, and the value that the trait
gives it, if its type is that of the value. -/
def askedCall : Name := "$asked"

/-- What the constant `k` that a trait promises of the type parameter whose
archetype is `a` is: a value, or a type with the bounds that all its traits
ask for. -/
def promised (a : StructDecl) (k : Name) : M (Option Meaning) := do
  let st ← get
  let p := st.source
  let traits := (if a.trait then [a] else []) ++ conformedTraits p a
  let cs := traits.flatMap fun tr => p.constants.filter fun c => c.owner == some tr.name && c.name == k
  let some c := cs.head? | pure none
  if !c.sig.params.isEmpty then return some (.family (a.name ++ "." ++ k) [("Self", .type (.struct a.name))] [])
  if a.methods.any (·.name == k) then return some (.value (.call (← marked (.duplicate k)) []) c.ty)
  -- A function that a trait asks for is no value before the type is known.
  if c.ty matches .fn .. && a.archetype then
    return some (.value (.call (← marked (.unexpectedKeyword "_Self")) []) c.ty)
  let key := s!"{a.name}.{k}"
  let asked (t : Ty) (args : List Expr) : Meaning :=
    .later key t (.call askedCall (.str a.name :: .str k :: args)) [("Self", .type (.struct a.name))] ⟨a.name, [], .noneType, [], none, false⟩ id
  let fixed := cs.filter fun c => c.ty == .unknown && c.bounds.isEmpty && c.value.isSome
  let bounded := cs.countP fun c => (memberBounds p c).isSome
  let typed := ((cs.filter fun c => (memberBounds p c).isNone && c.ty != .unknown).map (·.ty)).eraseDups
  -- The value of a member without a type is its type.
  let shown (c : CtConst) : Option String := c.value.bind fun e =>
    ((literalType? e) <|> writtenType p (fun _ => none) 20 e).map Print.tyText
  if (if bounded > 0 then 1 else 0) + typed.length + (if fixed.isEmpty then 0 else 1) > 1 ||
      ((fixed.filterMap shown).eraseDups.length > 1) then
    let isType (c : CtConst) := (memberBounds p c).isSome || (c.value.bind (writtenType p (fun _ => none) 20)).isSome
    if cs.any isType then return some (.type (.struct (← marked (.duplicate k))))
    return some (.value (.call (← marked (.duplicate k)) []) c.ty)
  match fixed.head?, cs.filterMap (memberBounds p) with
  | some c, _ => pure (some (asked .unknown c.value.toList))
  | none, [] => pure (some (asked c.ty []))
  | none, bounds =>
    let b := archetypeName a.name k
    unless st.out.structs.any (·.name == b) do let _ ← declareBounded a.name k bounds.flatten.eraseDups
    pure (some (.type (.struct b)))

/-- The member with parameters of a trait that the family `g` of a type parameter
is, with the archetype of this and the member's name. -/
def askedFamily? (g : Name) : M (Option (Name × Name × CtConst)) := do
  let [a, k] := g.splitOn "." | return none
  let st ← get
  let some sd := st.out.structs.find? fun sd => sd.name == a && sd.archetype | return none
  let traits := conformedTraits st.source sd
  pure ((st.source.constants.find? fun c => c.name == k && traits.any fun tr => some tr.name == c.owner).map (a, k, ·))

/-- What the member `k` of the type parameter with the archetype `a` is, whose
trait gives it a value that is `m`: that value, if its type has no other, and
else one that is not known. -/
def askedValue (a k : Name) (m : Meaning) : M Meaning := do
  let key := s!"{a}.{k}"
  match m with
  | .value (.place (.var _)) _ => pure m
  | .value e t =>
    if (literalType? e).isSome then pure m else
    let t := settledTy t
    pure (.value (← symbolFor (unknownNorm t key) t) t)
  | .type (.struct x) => do
    let st ← get
    match st.out.structs.find? fun sd => sd.name == x && sd.archetype with
    | some sd => pure (.type (.struct (← declareBounded a k sd.conformances).name))
    | none => pure m
  | m => pure m

end MojoGrimoire.Comptime
