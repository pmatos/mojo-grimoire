import MojoGrimoire.Core.StaticMethods
import MojoGrimoire.Check.Env
import MojoGrimoire.Core.Extension

/-!
The traits that a program declares (#1333): finding them, the traits that
a struct conforms to through the ones it names, and whether a method of
a struct fits a requirement of one of them.

A trait is a declaration of the shape of a struct with `trait` set
(`MojoGrimoire.Core.StructDecl`). A struct conforms to the traits it
names among its conformances and to every trait those inherit. A method
fits a requirement when both are of one name, they take as many
parameters, each of the requirement's type with the trait standing for
the struct, they return that type, the method raises only if the
requirement does, and both or neither have the conventions of C (#1907). Each parameter of the method, `self` included, has the
requirement's convention, or `read` where the requirement's is `mut` or
`var`: a method that only reads its argument stands in for one that
changes it or owns it, never the reverse. The names of the parameters may
differ, but not where one of the two takes an argument by its name alone.
-/

namespace MojoGrimoire.Core

mutual
/-- The type `t` with the struct `a` replaced by the struct `b`, in it and
in the types it holds. -/
def Ty.renameStruct (a b : Name) : Ty → Ty
  | .struct s => .struct (if s == a then b else s)
  | .list t => .list (Ty.renameStruct a b t)
  | .listIter t k => .listIter (Ty.renameStruct a b t) k
  | .array t n => .array (Ty.renameStruct a b t) n
  | .fn ps r effect => .fn (FnParams.renameStruct a b ps) (Ty.renameStruct a b r) effect
  | t => t

/-- The parameters `ps` of a function type with the struct `a` replaced. -/
def FnParams.renameStruct (a b : Name) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.renameStruct a b t) (FnParams.renameStruct a b ps)
end

/-- Whether the method `fd` of the trait or type parameter `sd` is one that a
struct must have. A trait may have requirements and defaults of one name, which
`required` then holds once for each requirement; the body of a requirement is
that of `...`, a lone `pass`. The methods may have the internal names of overloads, which `required`
does not (`overloadName`). -/
def StructDecl.requires (sd : StructDecl) (fd : FunDecl) : Bool :=
  let m := if sd.required.contains fd.name then fd.name else baseName fd.name
  sd.required.contains m &&
    (sd.archetype || sd.methods.countP (fun gd => gd.name == m || baseName gd.name == m) ≤ sd.required.count m || fd.body == [.pass])

end MojoGrimoire.Core

namespace MojoGrimoire.Check

open MojoGrimoire.Core


/-- The trait of the program named `k`, if it declares one. -/
def findTrait (prog : Program) (k : Name) : Option StructDecl :=
  prog.structs.find? fun sd => sd.trait && sd.name == k

/-- The traits of the program that the declaration `sd` names among its
conformances, and the traits those inherit, each once, nearest first, up
to `fuel` levels. -/
def traitClosure (prog : Program) (sd : StructDecl) : Nat → List StructDecl
  | 0 => []
  | fuel + 1 =>
    let direct := sd.conformances.filterMap (findTrait prog)
    let all := direct ++ direct.flatMap (traitClosure prog · fuel)
    all.foldl (fun acc t => if acc.any (·.name == t.name) then acc else acc ++ [t]) []

/-- The traits that `sd` conforms to, directly or through inheritance. A
cycle of inheritance stops at the number of declarations. -/
def conformedTraits (prog : Program) (sd : StructDecl) : List StructDecl :=
  traitClosure prog sd (prog.structs.length + 1)

/-- Whether the convention `c` of a method's parameter fits the
convention `r` of the requirement's: the same, or `read` for `mut`, `ref` or
`var`. -/
def convFits (r c : Conv) : Bool :=
  c == r || (c == .read && (r == .mutable || r == .owned || r == .ref))

/-- The markers among the parameters of the method `m` of `s`. -/
def methodMarkers (prog : Program) (s m : Name) : Markers :=
  (prog.markers.lookup (s ++ "." ++ m)).getD {}

/-- Whether the parameters `ps`, with the markers `m`, have the names of
the parameters `qs`, with the markers `n`, at each index where one of the
two takes its name alone (#1740). -/
def keywordsAgree (m n : Markers) (ps qs : List Param) : Bool :=
  (ps.zip qs).zipIdx.all fun ((p, q), i) =>
    !(m.keywordOnly i || n.keywordOnly i) || p.name == q.name

/-- The signature of the function `fd` with the type of the `out` parameter that is
its result, if it has one, as its result (`tests/sweep/literal-types/README.md`). -/
def withResult (fd : FunDecl) : FunDecl :=
  fd.resultOut.elim fd fun r => { fd with params := fd.params.filter (·.name != r.name), result := r.ty }

/-- Whether the method `fd` of the struct `s` fits the requirement `req`
of the trait `k`, each with its result given in either way (`withResult`). -/
def fitsRequirement (prog : Program) (k s : Name) (req fd : FunDecl) : Bool :=
  let (req, fd) := (withResult req, withResult fd)
  let ty (t : Ty) := Ty.renameStruct k s t
  -- `Self` in a struct with origin parameters names them (#1822).
  let own (t : Ty) := if isOwn s t then .struct s else t
  copiedName fd.name == copiedName req.name && fd.params.length == req.params.length &&
    (req.params.zip fd.params).all (fun (r, p) => ty r.ty == own p.ty && convFits r.conv p.conv) &&
    ty req.result == own fd.result && (!fd.raises || req.raises && ty req.error == fd.error) &&
    (fd.effect == .abiC) == (req.effect == .abiC) &&
    (req.params.zip fd.params).all (fun (r, p) => isPack r.name == isPack p.name) &&
    keywordsAgree (methodMarkers prog k req.name) (methodMarkers prog s fd.name) req.params fd.params

/-- The name in the program of the method at the place `j` of the struct `sd`, whose own name is `m`. -/
def nthName (sd : StructDecl) (m : Name) (j : Nat) : Name := overloadName m ((sd.methods.take j).countP (·.name == m))

/-- The methods of `sd`, each by the name that its markers have (`nthName`). -/
def numbered (sd : StructDecl) : List FunDecl :=
  sd.methods.zipIdx.map fun (fd, j) => { fd with name := nthName sd fd.name j }

/-- The places among the methods of the struct `sd` of those that fit the requirement number `k` of the trait `tr`. -/
def fittingAt (prog : Program) (tr sd : StructDecl) (k : Nat) : List Nat :=
  (tr.methods[k]?).elim [] fun req => (sd.methods.zipIdx.filter fun (fd, j) => fd.name == req.name &&
    fitsRequirement prog tr.name sd.name { req with name := nthName tr req.name k } { fd with name := nthName sd req.name j }).map (·.2)

/-- The place among the methods of the struct `sd` of the one that meets the requirement number `k` of the trait `tr`: one of the
struct, or of an extension that gives a trait. -/
def witnessAt? (prog : Program) (tr sd : StructDecl) (k : Nat) : Option Nat := do
  let req ← tr.methods[k]?
  let fitting := fittingAt prog tr sd k
  (fitting.find? fun j => prog.isWitness (sd.name ++ "." ++ nthName sd req.name j)) <|> fitting.head?

/-- What a prelude trait of one method requires of the type `a`, a method that
reads the value: `Sized` a `__len__` that gives an `Int`, and so on for the
method of each other trait, which may raise under a `Raising` one (#2047).
`Absable` and `Roundable` ask for another value of `a`. `Roundable` also
requires a `__round__` that takes the number of digits, which is not checked.
`Writer` requires a `write_string` that takes a view of a text (#2056). -/
def preludeRequirement (a k : Name) : Option FunDecl :=
  let self : Param := ⟨.read, "self", .struct a⟩
  let gives (m : Name) (t : Ty) (raises : Bool := false) : Option FunDecl :=
    some ⟨m, [self], t, [], none, raises⟩
  match k with
  | "Sized" => gives "__len__" .int
  | "SizedRaising" => gives "__len__" .int true
  | "Boolable" => gives "__bool__" .bool
  | "Intable" => gives "__int__" .int
  | "IntableRaising" => gives "__int__" .int true
  | "Floatable" => gives "__float__" (.num (.float .float64))
  | "FloatableRaising" => gives "__float__" (.num (.float .float64)) true
  | "Absable" => gives "__abs__" (.struct a)
  | "Roundable" => gives "__round__" (.struct a)
  | "Identifiable" => some ⟨"__is__", [self, ⟨.read, "other", .struct a⟩], .bool, [], none, false⟩
  | "Writer" => some ⟨"write_string", [⟨.mutable, "self", .struct a⟩, ⟨.read, "string", textSpan⟩], .noneType, [], none, false⟩
  | _ => none

/-- The initializers of the struct `sd`, by which it meets a requirement for
one: those it declares, and the one that takes a value for each field, if it
asks for that. -/
def ownInits (sd : StructDecl) : List FunDecl :=
  (if sd.fieldwiseInit then [⟨"__init__", ⟨.out, "self", .struct sd.name⟩ :: sd.fields.map fun (f, t) => ⟨.read, f, t⟩,
    .noneType, [], none, false⟩] else []) ++ sd.earlierInits ++ sd.init.toList

/-- The first requirement of a trait that the struct `sd` conforms to and
that none of its methods fits, as the trait's name; none when it meets
them all. Whether either of the two is static does not matter: the receiver counts as the
first parameter. A type of the library meets its own. The traits come in the order `conformedTraits` gives, and their
requirements in the order of their declarations. -/
def unmetOwn (prog : Program) (sd : StructDecl) : Option Name :=
  let prelude := (boundNames prog (prog.structs.length + 1) sd.conformances).find? fun k =>
    !prog.structs.any (·.name == k) && (preludeRequirement sd.name k).any fun req => !sd.methods.any fun fd =>
      fitsRequirement prog k sd.name req fd && !sd.statics.contains fd.name
  prelude <|> (conformedTraits prog sd).findSome? fun t =>
    let reqs := t.methods.filter t.requires
    if reqs.all (fun req => (sd.methods ++ ownInits sd).any (fitsRequirement prog t.name sd.name req)) then none
    else some t.name

/-- The requirements of a prelude trait that an extension must meet beside that of
`preludeRequirement`, since it takes no default of the trait: the names of methods. -/
def givenRequirements : Name → List Name
  | "Writable" => ["write_to", "write_repr_to"]
  | "Hashable" => ["__hash__"]
  | "Equatable" => ["__eq__", "__ne__"]
  | "Comparable" => ["__lt__", "__gt__", "__le__", "__ge__"]
  | _ => []

/-- The traits that the extension `e` of the program gives, with what they inherit. -/
def givenBounds (prog : Program) (e : Extension) : List Name :=
  (boundNames prog (prog.structs.length + 1) e.traits).filter (!e.orphans.contains ·)

/-- The declarations of those of `givenBounds` that the program declares, for the struct `sd`. -/
def givenDecls (prog : Program) (sd : StructDecl) (e : Extension) : List StructDecl :=
  (conformedTraits prog { sd with conformances := e.traits }).filter (!e.orphans.contains ·.name)

/-- The first trait that an extension of the struct `sd` lists and whose requirements are not met,
as the trait's name. Each needs exactly one method that fits, of the struct or of the
extension, and none more in another extension that gives the trait too; the trait's own
defaults do not count. Where the extension stands away from both, it gives nothing, and the struct needs
the methods itself (#2503). -/
def unmetGiven (prog : Program) (sd : StructDecl) : Option Name :=
  let extensions := prog.extensionsOf sd.name
  if extensions.all fun e => e.traits.isEmpty && e.orphans.isEmpty then none else
  let methods := ((numbered sd).zipIdx.map fun (fd, i) => (fd, sd.staticAt i)).zip (prog.methodOrigins sd)
  let first (names : List Name) (decls : List StructDecl) (met : Name → (FunDecl → Bool → Bool) → Bool) : Option Name :=
    let unmetPrelude := (names.filter fun k => !prog.structs.any (·.name == k)).find? fun k =>
      (preludeRequirement sd.name k).any (fun req => !met k fun fd static => fitsRequirement prog k sd.name req fd && !static) ||
        (givenRequirements k).any fun m => !met k fun fd _ => baseName fd.name == m
    let unmet := decls.filter fun t => !((numbered t).all fun req =>
      met t.name (fun fd _ => fitsRequirement prog t.name sd.name req fd) ||
        baseName req.name == "__init__" && (ownInits sd).any (fitsRequirement prog t.name sd.name req))
    ((unmetPrelude.toList ++ unmet.map (·.name)).mergeSort (· ≤ ·)).head?
  extensions.findSome? fun e =>
    let of (n : Option Nat) (fits : FunDecl → Bool → Bool) : Nat := methods.countP fun ((fd, static), origin) => origin == n && fits fd static
    let away := { e with traits := e.orphans, orphans := [] }
    let vain := if e.orphans.isEmpty then none else first (givenBounds prog away) (givenDecls prog sd away) fun _ fits =>
      of none fits == 1 && of (some e.number) fits == 0
    -- A trait that it inherits and another extension lists is met there.
    let elsewhere (k : Name) := !e.traits.contains k && extensions.any fun o => o.number != e.number && o.traits.contains k
    vain <|> first ((givenBounds prog e).filter (!elsewhere ·)) ((givenDecls prog sd e).filter (!elsewhere ·.name)) fun k fits =>
      of none fits + of (some e.number) fits == 1 &&
        extensions.all fun o => o.number == e.number || !o.traits.contains k || of (some o.number) fits == 0

@[inherit_doc unmetOwn]
def unmetTrait (prog : Program) (sd : StructDecl) : Option Name :=
  if isAppliedName sd.name then none else
  if prog.decorators.isEmpty || (prog.extensionsOf sd.name).isEmpty then unmetOwn prog sd else
    let origins := prog.methodOrigins sd
    let own := { sd with conformances := sd.conformances.filter (!prog.isGiven sd.name ·), methods := (sd.methods.zip origins).filterMap fun (fd, origin) => if origin.isNone then some fd else none }
    -- What extensions give was checked with all the methods of the struct (`MojoGrimoire.Comptime.declaredGiven`).
    unmetOwn prog own

/-- Whether the function `fd` of the program returns a reference into a parameter
whose type is a type parameter or `Self` of a trait, and which is not a `ref` one: a
type that is register-passable would have no memory there. -/
def returnsOpenOrigin (prog : Program) (fd : FunDecl) : Bool :=
  fd.originNames.any fun x => fd.params.any fun q => q.name == x && (q.conv == .read || q.conv == .mutable) &&
    match q.ty with
    | .struct s => s == "Self" || (findStruct prog s).any fun sd => sd.trait || sd.archetype
    | _ => false

/-- The error of the first signature that `returnsOpenOrigin`, which comes after those of all bodies. -/
def checkOpenOrigins (prog : Program) : Except Rejection Unit := do
  for sd in prog.structs do
    if sd.trait then if let some fd := sd.methods.find? (returnsOpenOrigin prog) then
      throw ⟨sd.name ++ "." ++ fd.name, .escapingReference fd.name⟩
  if let some fd := prog.funs.find? (returnsOpenOrigin prog) then throw ⟨fd.name, .escapingReference fd.name⟩

/-- Rejects the first struct of the program, in the order of the
declarations, that does not meet a requirement of a trait it conforms to
(`unmetTrait`), as `traitConformance`, at the struct (#1333). A type parameter
meets those of its bounds. -/
def checkTraitRequirements (prog : Program) : Except Rejection Unit := do
  for sd in prog.structs do
    if sd.trait || sd.archetype then continue
    if let some k := unmetTrait prog sd then throw ⟨sd.name, .traitConformance sd.name k⟩
  checkOpenOrigins prog

end MojoGrimoire.Check
