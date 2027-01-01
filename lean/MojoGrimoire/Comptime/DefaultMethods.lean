import MojoGrimoire.Comptime.Members

/-!
The default methods that traits have for the structs that conform to them
(#2057).

A default is one more method of the struct, unless the struct has one for the
same calls. Two traits with defaults for the same calls leave the choice to
the struct, which then needs a method of its own
(`tests/sweep/trait-inheritance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A default method of a trait: the trait, the method and its signature in
brackets, and its names in `Program.defaults` and in `Program.signatures`. -/
structure Default where
  trait : StructDecl
  source : FunDecl
  sig : CtSig
  key : Name

/-- Whether a call that `fd` fits also fits `gd`, by the types of their
parameters in the declaration `sd`, where `sig` and `sig'` are their signatures
in brackets. -/
def sameCall (p : Program) (sd : StructDecl) (fd gd : FunDecl) (sig sig' : CtSig) : Bool :=
  fd.name == gd.name && sig.params.length == sig'.params.length && fd.params.length == gd.params.length &&
    (!sig.params.isEmpty || (fd.params.zip gd.params).all fun (x, y) => typeIn p sd x.ty == typeIn p sd y.ty)

/-- Whether the method `gd` of the struct `sd`, for the same calls as the default `fd` of
one of its traits, stands for this. It gives the same result, takes each value as the
default does or only reads it, raises only if the default does, and asks no more of its
type parameters. `sig'` and `sig` are their signatures in brackets. -/
def standsFor (p : Program) (sd : StructDecl) (gd fd : FunDecl) (sig' sig : CtSig) : Bool :=
  let bounds (q : CtParam) := boundNames p (p.structs.length + 1) q.bounds
  (typeIn p sd fd.result == typeIn p sd gd.result || !sig.params.isEmpty) && (!gd.raises || fd.raises) &&
    (fd.params.zip gd.params).all (fun (r, q) => convFits r.conv q.conv) &&
    (sig.params.zip sig'.params).all fun (r, q) => (bounds q).all (bounds r).contains

/-- The default methods that the traits of `sd` have for it. One that a method
of `sd` stands for is not among them; any other is one more overload
(`tests/sweep/trait-inheritance/README.md`). An extension takes none (#2503). -/
def offeredDefaults (p : Program) (sd : StructDecl) : List Default :=
  (conformedTraits p sd).flatMap fun tr => tr.methods.zipIdx.filterMap fun (fd, k) =>
    let own := FunDecl.renameStruct tr.name sd.name fd
    let sig := (signature? p (methodKey tr k)).getD {}
    let inits := (sd.earlierInits ++ sd.init.toList).map (·.params) ++ if sd.fieldwiseInit then [⟨.out, "self", .struct sd.name⟩ :: sd.fields.map fun (f, t) => ⟨.owned, f, t⟩] else []
    let ofExtension := if p.mark.isEmpty || p.decorators.isEmpty then [] else p.methodOrigins sd
    let has := fd.name == "__init__" && (inits.any fun ps => sameCall p sd own { own with params := ps } {} {}) ||
      sd.methods.zipIdx.any fun (gd, j) => !(ofExtension[j]?).any (·.isSome) &&
      let sig' := (signature? p (methodKey sd j)).getD {}
      sameCall p sd own gd sig sig' && standsFor p sd gd own sig' sig && tr.staticAt k == sd.staticAt j
    if tr.requires fd || has then none else
      let key := overloadName fd.name ((tr.methods.take k).countP (·.name == fd.name))
      some { trait := tr, source := fd, sig, key := tr.name ++ "." ++ key }

/-- Whether the defaults `a` and `b` are for calls of the struct `s` with the
same arguments. -/
def Default.clash (p : Program) (s : StructDecl) (a b : Default) : Bool :=
  sameCall p s (FunDecl.renameStruct a.trait.name s.name a.source) (FunDecl.renameStruct b.trait.name s.name b.source) a.sig b.sig

/-- Whether the traits of the defaults `a` and `b` leave the choice between them to the
struct `s`: they are for the same calls and give the same type. Two that give different
types are two methods. -/
def Default.same (p : Program) (s : StructDecl) (a b : Default) : Bool :=
  let result (d : Default) := typeIn p s (Ty.renameStruct d.trait.name s.name d.source.result)
  a.clash p s b && result a == result b

/-- The struct `sd` with the methods that it declares alone, without those that
its traits give it. -/
def asDeclared (sd : StructDecl) : M StructDecl := do
  pure { sd with methods := sd.methods.take (((← get).declaredMethods.lookup sd.name).getD sd.methods.length) }

/-- The methods that a trait of the library gives, each with its result and whether the type
of its other parameter is the struct's own. Else it is a writer or a hasher of any type. -/
def libraryDefaults : List (Name × Name × Ty × Bool) :=
  [("Writable", "write_to", .noneType, false), ("Writable", "write_repr_to", .noneType, false),
   ("Hashable", "__hash__", .noneType, false), ("Equatable", "__eq__", .bool, true), ("Equatable", "__ne__", .bool, true),
   ("Comparable", "__gt__", .bool, true), ("Comparable", "__le__", .bool, true), ("Comparable", "__ge__", .bool, true)]

/-- The trait of the library that gives the struct `sd` a method for the same calls as the
default `d`, if one does (`tests/sweep/writers/README.md`). `Copyable` gives `copy`. -/
def Default.libraryClash? (p : Program) (sd : StructDecl) (d : Default) : Option Name := do
  if d.source.name == "copy" && d.source.params.length == 1 && conformsTo p (.struct sd.name) "Copyable" then return "Copyable"
  let [_, other] := d.source.params | none
  let t := typeIn p sd (Ty.renameStruct d.trait.name sd.name other.ty)
  let any := (openTrait? t).isSome || d.sig.params.any fun q => other.ty == .struct q.name
  (·.1) <$> libraryDefaults.find? fun (k, m, u, own) => m == d.source.name && u == d.source.result &&
    (if own then t == typeIn p sd (.struct sd.name) else any) && conformsTo p (.struct sd.name) k

/-- The methods that two traits of the struct `sd` give it, one of which may be a
trait of the library (`Default.libraryClash?`), each with its error. -/
def doubleDefaults (sd : StructDecl) : M (List (Name × CheckError)) := do
  let p := (← get).source
  let given := offeredDefaults p (← asDeclared sd)
  let library := given.filterMap fun d => (d.libraryClash? p sd).map fun k => (d.source.name, .traitConformance sd.name k)
  pure <| library ++ (given.zipIdx.filter fun (d, k) => (given.take k).any fun e => Default.same p sd d e).map
    fun (d, _) => (d.source.name, .traitConformance sd.name d.trait.name)

/-- The methods of the struct `sd` that no call can tell apart: a default of a trait takes
the same arguments as a method of the struct, or as the default of another trait, but has
another result. Only a call through a trait finds the one that this asks for. -/
def ambiguousDefaults (sd : StructDecl) : M (List Name) := do
  let p := (← get).source
  let own ← asDeclared sd
  let results (tr : StructDecl) (fd : FunDecl) := typeIn p sd (Ty.renameStruct tr.name sd.name fd.result)
  let hidden := (conformedTraits p sd).flatMap fun tr => (tr.methods.zipIdx.filter fun (fd, k) =>
    !tr.requires fd && own.methods.zipIdx.any fun (gd, j) => gd.name == fd.name &&
      sameCall p sd (FunDecl.renameStruct tr.name sd.name fd) gd ((signature? p (methodKey tr k)).getD {}) ((signature? p (methodKey sd j)).getD {}) &&
      tr.staticAt k == sd.staticAt j && results tr fd != typeIn p sd gd.result).map (·.1.name)
  let given := offeredDefaults p own
  let twice := (given.zipIdx.filter fun (d, k) => (given.take k).any fun e =>
    Default.clash p sd d e && results d.trait d.source != results e.trait e.source).map (·.1.source.name)
  pure (hidden ++ twice).eraseDups

/-- The program `p` and the declaration `sd` with the initializer `d` of a trait,
last among those that `sd` declares. -/
def takingInit (p : Program) (sd : StructDecl) (d : Default) : Program × StructDecl :=
  let n := (sd.earlierInits ++ sd.init.toList).length
  ({ p with signatures := if d.sig == {} then p.signatures else p.signatures ++ [(signatureKey (some sd.name) "__init__" n, d.sig)] },
    { sd with
      replacedInits := sd.replacedInits ++ sd.init.toList, init := some (FunDecl.renameStruct d.trait.name sd.name d.source)
      implicitInits := sd.implicitInits.map fun k => if k ≥ n then k + 1 else k })

/-- The program `p` where each struct has the default methods of its traits
(`offeredDefaults`), with their default values, markers and decorators. When
`stubs` holds, their bodies are left out, since those are checked where the
trait stands. Such a struct names each as `required`, which says that what dies in
the body is looked at in the trait alone (`uncheckedEnds`). -/
def withDefaults (p : Program) (stubs : Bool) : Program :=
  p.structs.foldl (init := { p with structs := [] }) fun q sd =>
    if sd.trait then { q with structs := q.structs ++ [sd] } else
    let ms := (offeredDefaults p sd).foldl (init := []) fun acc d => if acc.any (Default.same p sd d) then acc else acc ++ [d]
    let ts := conformedTraits p sd
    let sd := { sd with copying := inheritedCopying sd ts, registerPassable := inheritsTrivial sd ts }
    let (q, sd) := ms.foldl (init := (q, sd)) fun (q, sd) d =>
      let isInit := d.source.name == "__init__"
      let before := if isInit then (sd.earlierInits ++ sd.init.toList).length else sd.methods.countP (·.name == d.source.name)
      let own := s!"{sd.name}.{overloadName d.source.name before}"
      let d := if stubs then { d with source := { d.source with body := stubBody } } else d
      let beside := !isInit && sd.methods.any fun gd => gd.name == d.source.name && gd.params.length == d.source.params.length
      let (q, sd) := if isInit then takingInit q sd d else takingMethods q sd [(d.trait, d.source, d.sig)]
      let sd := if isInit || before != 0 then sd else { sd with required := sd.required ++ [d.source.name] }
      let copied {α : Type} (xs : List (Name × α)) : List (Name × α) := xs ++ ((xs.lookup d.key).map (own, ·)).toList
      ({ q with defaults := copied q.defaults, markers := if beside then q.markers ++ [(own, { (q.markers.lookup d.key).getD {} with supplied := true })] else copied q.markers, decorators := copied q.decorators }, sd)
    { q with structs := q.structs ++ [sd] }

end MojoGrimoire.Comptime
