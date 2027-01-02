import MojoGrimoire.Comptime.GivenTraits
import MojoGrimoire.Comptime.Requirements
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.Conformance

/-!
What a trait misses in a struct that an extension gives it to (#2503).

A constant that the trait declares must be one of the struct itself, a default one too. A method whose type names such
a constant never meets a requirement, whoever declares it, and the traits that say how values are copied, moved, destroyed
and iterated cannot come from an extension.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The traits of the prelude that a struct has by its own declaration alone. -/
def ownTraitsOnly : List Name :=
  ["Copyable", "Movable", "Deinitable", "Iterable", "IterableOwned", "Iterator", "RegisterPassable", "TrivialRegisterPassable"]

/-- The struct `sd`, made of one of the program `source`, as the bodies see it when its extensions give it a trait that
says how values are copied, moved or destroyed. The struct does not meet that, which is reported after the errors of
the bodies (`declaredGiven`). -/
def withGivenValues (source : Program) (sd : StructDecl) : StructDecl :=
  match ((source.extensionsOf sd.name).flatMap (·.traits)).filter ["ImplicitlyCopyable", "Movable", "Deinitable"].contains with
  | [] => sd
  | ks => withTraits sd ks

/-- The first trait that an extension gives the struct `sd` of the program `source` and that needs a member which no
extension can give. -/
def lacksForGiven (source : Program) (sd : StructDecl) : Option Name :=
  let own := boundNames source (source.structs.length + 1) sd.conformances
  let isOwn (c : CtConst) := c.owner == some sd.name && !(source.extensionsOf sd.name).any (·.constants.contains c.name)
  -- A method with a `where` of its own meets nothing.
  let conditional (m : Name) :=
    let of := (sd.methods.zipIdx.filter (·.1.name == m)).map (·.2)
    !of.isEmpty && of.all fun k => (whereOf source sd k).isSome
  (source.extensionsOf sd.name).findSome? fun e =>
    -- One that stands away from both the struct and the trait needs as much.
    let e := { e with traits := e.traits ++ e.orphans, orphans := [] }
    let builtin := (givenBounds source e).find? fun k => ownTraitsOnly.contains k && !own.contains k &&
      !((k == "Movable" || k == "Deinitable") && !sd.optsOut k && ((conditionsOf source sd).lookup k).isNone)
    builtin <|> ((givenDecls source sd e).find? fun tr =>
      let cs := source.constants.filter (·.owner == some tr.name)
      cs.any (fun c => !source.constants.any fun d => isOwn d && d.name == c.name) ||
        tr.methods.any (conditional ·.name) ||
        tr.methods.any fun fd => (fd.result :: fd.params.map (·.ty)).any fun t =>
          ((Print.tyText t).splitOn "Self.").tail.any fun s =>
            cs.any (·.name == (s.takeWhile fun c => c.isAlphanum || c == '_').toString)).map (·.name)

/-- The first trait that an extension gives the struct `sd`, whose methods are `ms`, `made` in the program, and that has a
requirement with compile-time code that is not met as `unmetGiven` tells for the others. -/
def unmetOpen (r : Reader) (sd made : StructDecl) (ms : List Own) : M (Option Name) := do
  let source := (← get).source
  let extensions := source.extensionsOf sd.name
  let methods := ((ms.zip made.methods).zip (source.methodOrigins sd))
  for e in extensions do
    for tr in givenDecls source sd e do
      let giving := extensions.filter fun o => o.number == e.number || o.traits.contains tr.name
      if !e.traits.contains tr.name && giving.length > 1 then continue
      for (req, k, sig) in openMethods source tr do
        let around ← takeExtra
        let fitting ← methods.filterM fun ((o, fd), origin) => do
          if origin.any fun n => !giving.any (·.number == n) then return false
          meetsRequirement r sd tr req k sig o fd
        let _ ← takeExtra
        around.forM addExtra
        unless fitting.length == 1 do return some tr.name
  return none

/-- The markers that tell whether the struct `made`, whose methods are `ms`, meets a requirement without compile-time code:
those of its methods and of such requirements, by the names that `numbered` gives them in the program. -/
def givenMarkers (source : Program) (made : StructDecl) (ms : List Own) : List (Name × Markers) :=
  let own := (ms.zip (Check.numbered made)).filterMap fun (o, fd) => (source.markers.lookup o.markerKey).map (made.name ++ "." ++ fd.name, ·)
  own ++ (source.structs.filter (·.trait)).flatMap fun tr =>
    let open_ := (openMethods source tr).map (·.2.1)
    let kept := ((tr.methods.zip (Check.numbered tr)).zipIdx.filter fun (_, k) => !open_.contains k).map (·.1)
    (kept.zip (Check.numbered { tr with methods := kept.map (·.1) })).filterMap fun ((_, was), fd) =>
      (source.markers.lookup (tr.name ++ "." ++ was.name)).map (tr.name ++ "." ++ fd.name, ·)

/-- Checks that what the extensions of the struct `sd`, whose methods are `ms`, give it has all that it needs. -/
def declaredGiven (r : Reader) (sd : StructDecl) (ms : List Own) : M Unit := do
  let { source, out, givers, extended, .. } ← get
  -- What an extension gives a type of the library is no method of its declaration.
  if givers.isEmpty && source.extensions.isEmpty || extended.contains sd.name then return
  let some made := findStruct out sd.name | return
  let given := (source.extensionsOf sd.name).flatMap (givenDecls source sd)
  -- A method of the struct itself, or of an extension, holds only under the condition of the struct, which none of these proves.
  unless ((signature? source sd.name).getD {}).claims.isEmpty do
    if let some tr := given.find? fun tr => tr.methods.any (tr.requires ·) then
      return ← addLate sd (.traitConformance sd.name tr.name)
  if let some k := lacksForGiven source sd then return ← addLate sd (.traitConformance sd.name k)
  if let some k := unmetGiven { out with decorators := source.decorators, markers := givenMarkers source made ms } made then return ← addLate sd (.traitConformance sd.name k)
  if let some k ← unmetOpen r sd made ms then return ← addLate sd (.traitConformance sd.name k)
  if source.constants.any fun c => given.any fun tr => c.owner == some tr.name then declaredMembers r sd given

end MojoGrimoire.Comptime
