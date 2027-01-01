import MojoGrimoire.Comptime.Packs
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.OpenConversions

/-!
The initializers of a struct in the program that runs, beside the plain ones
that its source declares.

One with parameters in brackets is one initializer for each set of their
values, and one more may make constants (`MojoGrimoire.Comptime.makeStruct`).
These come as the program needs them, so they stand after the plain ones but
the last, whose number then grows. All initializers of a struct have one name,
so a call tells the one that it chose by a name of its own: a last parameter,
which only its name gives, and which nothing reads.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Puts the declaration `sd` in the place of the struct of index `i` of the
program. -/
def setStruct (i : Nat) (sd : StructDecl) : M Unit :=
  modify fun st => { st with out := { st.out with structs := st.out.structs.set i sd } }

/-- Whether `fd` is the initializer that makes a constant from the values of its
fields (`madeMark`). -/
def isMadeInit (fd : FunDecl) : Bool := (fd.params[1]?).any (·.ty == .struct madeMark)

/-- The name of the parameter that tells the initializer `k` of a struct, which
has parameters in brackets, from the others where it is checked as declared. -/
def ownTag (k : Nat) : Name := s!"$own{k}"

/-- The name of the parameter that tells one initializer with values for its
parameters in brackets from the others, `n` instances after the first. -/
def instanceTag (n : Nat) : Name := s!"$of{n}"

/-- The initializer `fd` with the parameter `tag`, which tells it from the
others. -/
def taggedInit (tag : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params ++ [⟨.read, tag, .int⟩] }

/-- The markers `m` of the initializer `fd` where it has a parameter that tells it from
the others (`taggedInit`): only its name gives this one. -/
def taggedMarkers (fd : FunDecl) (m : Markers) : Markers :=
  { m with star := some (m.star.getD fd.params.length) }

/-- The call of the initializer of the struct `x` that has the parameter
`tag`. -/
def taggedCall (x tag : Name) (args : List Expr) : Expr :=
  .call x (args ++ [keywordArg tag (.int 0)])

/-- Whether `fd` is an initializer that no source declares so (`addInit`). -/
def isAddedInit (fd : FunDecl) : Bool :=
  isMadeInit fd || fd.params.any (·.name.startsWith "$of")

/-- All initializers that the struct `sd` declares, but those that copy or move,
in their order. -/
def writtenInits (sd : StructDecl) : List FunDecl := sd.earlierInits ++ sd.init.toList

/-- The struct `sd` with the initializers `inits` in the places of those that it
declares (`writtenInits`), as many. -/
def withWrittenInits (sd : StructDecl) (inits : List FunDecl) : StructDecl :=
  let step := fun ((done, left) : List FunDecl × List FunDecl) (fd : FunDecl) =>
    if fd.name == "__init__" then (done ++ left.take 1, left.drop 1) else (done ++ [fd], left)
  let (replacedInits, left) := sd.replacedInits.foldl step ([], inits)
  { sd with init := left.head?, replacedInits }

/-- The initializers of the struct `sd` of the program `p`, each with its
signature in brackets. -/
def initSignatures (p : Program) (sd : StructDecl) : List (FunDecl × CtSig) :=
  (writtenInits sd).zipIdx.map fun (fd, i) =>
    (fd, (signature? p (signatureKey (some sd.name) "__init__" i)).getD {})

/-- The struct `sd` of the program `p` without its initializers with parameters in
brackets, and the places of the others among all. -/
def withPlainInits (p : Program) (sd : StructDecl) : StructDecl × List Nat :=
  let all := initSignatures p sd
  let plain := (all.zipIdx.filter fun ((_, sig), _) => sig == {}).map (·.2)
  if plain.length == all.length then (sd, plain) else
  let step := fun ((kept, i) : List FunDecl × Nat) (fd : FunDecl) =>
    if fd.name != "__init__" then (kept ++ [fd], i)
    else (if plain.dropLast.contains i then kept ++ [fd] else kept, i + 1)
  let implicitInits := sd.implicitInits.filterMap fun k =>
    if k == all.length then some plain.length else plain.idxOf? k
  ({ sd with
      init := (plain.getLast?.bind (all[·]?)).map (·.1)
      replacedInits := (sd.replacedInits.foldl step ([], 0)).1, implicitInits }, plain)

/-- What inference is told of the `@implicit` initializers with parameters in brackets
of the struct `sd` of the program `p`: the traits of the types that each converts, where these
are all that it asks for. -/
def openInits (p : Program) (sd : StructDecl) : List (Name × Expr) :=
  (initSignatures p sd).zipIdx.filterMap fun ((fd, sig), i) =>
    if sig == {} || !sd.implicitInits.contains i then none else
    let named (k : Name) := preludeTraits.contains k || (findStruct p k).any (·.trait)
    let t := (fd.params[1]?).elim Ty.unknown (·.ty)
    let bounds := match sig.params with
      | [q] => if t == .struct q.name && sig.claims.isEmpty && q.kind == .either && !q.bounds.isEmpty && q.bounds.all named
          then some q.bounds else none
      | _ => none
    some (openInitEntry bounds t)

/-- Tells inference of the `@implicit` initializers with parameters in brackets that
the struct `x` of the program has from the struct `sd` of the source (`openInits`). -/
def tellOpenInits (x : Name) (sd : StructDecl) : M Unit := do
  let entries := openInits (← get).source sd
  unless entries.isEmpty do
    modify fun st => { st with out := { st.out with
      defaults := st.out.defaults ++ [(openInitsKey x, entries)]
      structs := st.out.structs.map fun of =>
        if of.name == x then { of with implicitInits := of.implicitInits ++ [openInitPlace] } else of } }

/-- Gives the markers of the initializers of the struct `s` with a `*`: an earlier declaration that calls one needs
what tells it from the others. -/
def tellStarredInits (s : Name) : M Unit := do
  let source := (← get).source
  let told := source.markers.filter fun (x, m) => baseName x == s ++ ".__init__" && m.star.isSome && m.refs.isEmpty &&
    (defaultParams source x).1.all fun p => (packTyName? p.ty).isNone
  unless told.isEmpty do modify fun st => { st with out := { st.out with markers := st.out.markers ++ told } }

/-- The name `key` of a declaration in `Program.defaults`, in the program `p`:
the last plain initializer of a struct counts the added ones before it
(`addInit`). -/
def countedKey (p : Program) (key : Name) : Name :=
  match key.splitOn "." with
  | [s, m] =>
    let last := (findStruct p s).bind fun (sd : StructDecl) =>
      let added := sd.earlierInits.countP isAddedInit
      if sd.init.any (!isAddedInit ·) && added > 0 then some (sd.earlierInits.length - added, sd.earlierInits.length) else none
    match last with
    | some (k, n) => if m == overloadName "__init__" k then s ++ "." ++ overloadName "__init__" n else key
    | none => key
  | _ => key

/-- The name in `Program.defaults` of the initializer of the struct `x` of the
program `p` that has the parameter `tag`. -/
def taggedKey (x tag : Name) (p : Program) : Name :=
  let inits := ((findStruct p x).map writtenInits).getD []
  overloadName (x ++ ".__init__") (inits.findIdx fun fd => fd.params.any (·.name == tag))

/-- The keys under which the program `p` keeps default values, markers and
decorators, each once. -/
def declaredKeys (p : Program) : List Name :=
  (p.defaults.map (·.1) ++ p.markers.map (·.1) ++ p.decorators.map (·.1)).eraseDups

/-- Gives the struct `x` of the program one more initializer, and tells its
place. It stands after all but the last one, so that the places of the others
stay as they are. -/
def addInit (x : Name) (fd : FunDecl) : M Slot := do
  let out := (← get).out
  let i := out.structs.findIdx (·.name == x)
  let some sd := out.structs[i]? | outside "a struct that is not there"
  let before := sd.earlierInits.length
  let sd := { sd with implicitInits := sd.implicitInits.map fun k => if k ≥ before && k != openInitPlace then k + 1 else k }
  if sd.init.isNone then
    setStruct i { sd with init := some fd }
    return .init i
  setStruct i { sd with replacedInits := sd.replacedInits ++ [fd] }
  let name (k : Nat) := overloadName (x ++ ".__init__") k
  let key (key : Name) := if key == name before then name (before + 1) else key
  modify fun st => { st with out := { st.out with
    defaults := st.out.defaults.map fun (k, ds) => (key k, ds)
    markers := st.out.markers.map fun (k, m) => (key k, m)
    decorators := st.out.decorators.map fun (k, ds) => (key k, ds) } }
  return .replaced i sd.replacedInits.length

end MojoGrimoire.Comptime
