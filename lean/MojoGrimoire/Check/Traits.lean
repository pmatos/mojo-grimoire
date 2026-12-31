import MojoGrimoire.Check.Declarations
import MojoGrimoire.Core.Closure
import MojoGrimoire.Core.StaticTuple

/-!
The rules that the traits a struct declares set on its declaration, past
those of copying. A struct that declares either register trait holds
only fields that satisfy that trait. The trivial trait also forbids
a destructor. A struct that breaks either rule breaks the trait,
`traitConformance`, the one class that the human chose on 2026-11-21 for
a struct that breaks a trait it declares (#217). Comparable requires
strict order. Deriving equality requires each field to conform to
Equatable once the method is instantiated (#194).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The trait whose rules on a declaration `traitConformance` reports here. -/
def trivialTrait : Name := "TrivialRegisterPassable"

@[inherit_doc trivialTrait] def registerTrait : Name := "RegisterPassable"

/-- Rejects a struct that declares `TrivialRegisterPassable` and a
destructor, `__deinit__` or its older name `__del__`: its values are
destroyed trivially. The compiler reports it where it resolves the
struct, once its fields have distinct names and no method has a field's
name (`checkFieldNames`), and before the destructor's shape, the types
of the fields and the initializers. A struct that `declaresDestructor`
has one, and so does one whose destructor declarations are kept beside
its initializers. -/
def checkTrivialDestructor (sd : StructDecl) : Except CheckError Unit := do
  let own := declaresDestructor sd || !sd.deinitDecls.isEmpty || sd.copyInit.isSome || sd.moveInit.isSome
  let wrong ← if sd.registerPassable && own then pure trivialTrait
    else if sd.conformances.contains registerTrait && sd.moveInit.isSome then pure registerTrait
    else return
  checkFieldNames sd
  throw (.traitConformance sd.name wrong)

/-- Whether the struct `v` is register-passable (`passedInRegisters`). -/
def registerPassableStruct (prog : Program) (v : Name) : Bool :=
  (findStruct prog v).any fun sd => passedInRegisters sd || sd.conformances.contains trivialTrait

/-- A field must meet the register trait its struct declares. The trivial
trait requires a type used by value (`byValueIn`). The weaker trait also
accepts a struct that declares only `RegisterPassable` (#1402), a view, and a `Variant` of such types. The lanes of
a vector, or the elements of a static tuple, are used by value though an array
holds them (#1813, #2060), and the trait of an optional value is that of what it holds. A `StaticString` meets both. -/
def checkRegisterField (prog : Program) (sd : StructDecl) (t : Ty) : Except CheckError Unit := do
  -- What the closure holds has told that it is in registers.
  if sd.name.startsWith closureStart then return
  if isVectorName sd.name || isStaticTupleName sd.name || isOptionalName sd.name || t == staticText then return
  if sd.registerPassable then
    unless byValueIn prog t do throw (.traitConformance sd.name trivialTrait)
  else if sd.conformances.contains "RegisterPassable" then
    if t.byValue || t matches .listIter _ (.view _) then return
    if let .struct v := t then
      if registerPassableStruct prog v then return
      let held (u : Ty) : Bool := u.byValue || match u with
        | .struct w => registerPassableStruct prog w
        | _ => false
      if isVariantName v && (findStruct prog v).any fun sd => sd.fields.all (held ·.2) then return
    throw (.traitConformance sd.name "RegisterPassable")

/-- Rejects the struct `sd` at a field whose values it cannot destroy, as they
lack `Deinitable`: a struct that is `Deinitable` and declares no destructor has
one that destroys each field. The initializer that `@fieldwise_init` gives
needs each field to move or to be copied as well (#2051). A type of tuples may name
elements that do neither: only making one needs that (#2047). -/
def checkFieldEnds (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if sd.trait then return
  let ends := sd.optsOut "Deinitable" || sd.deinit.isSome
  let unmoved (t : Ty) := !isTupleName sd.name && lacksBound prog t "Movable" && copyingOf prog t != .implicit
  if sd.fields.any fun (_, t) => (!ends && lacksBound prog t "Deinitable") || (sd.fieldwiseInit && unmoved t) then
    throw (.recursiveStruct sd.name)

/-- Rejects the struct `sd` when a move of its values would move a field that
cannot be moved: it is `Movable` and declares no move initializer (#2051). -/
def checkFieldMoves (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if sd.trait || sd.optsOut "Movable" || sd.moveInit.isSome then return
  if sd.fields.any fun (_, t) => lacksBound prog t "Movable" && copyingOf prog t != .implicit then
    throw (.traitConformance sd.name "Movable")

/-- A parameter whose origin cannot be returned once every name resolves
(#225, #888). A `read` parameter passed by value fails earlier, at its
name. A struct that declares `RegisterPassable` has the same restriction
on origins without the copy rules of `TrivialRegisterPassable`, and so has a
type parameter, which such a struct may stand for (#934). -/
def registerOrigin (prog : Program) (p : Param) : Bool :=
  let explicit := match p.ty with
    | .struct s => (findStruct prog s).any fun sd => sd.archetype || sd.trait || sd.conformances.contains "RegisterPassable"
    | _ => false
  match p.conv with
  | .read => explicit
  | .mutable | .owned => byValueIn prog p.ty || explicit
  | _ => false

/-- The second operand of a method supplied by a trait. A source
identifier cannot contain a dollar sign. -/
def defaultOther : Name := "$other"

/-- Only methods supplied by a comparison trait use this reserved operand. -/
def suppliedComparison (fd : FunDecl) : Bool :=
  fd.params.any (·.name == defaultOther)

/-- The two operands read values of the struct. The Boolean result may
be written as an `out` parameter, which is not an operand (#215). -/
def comparisonShape (s : Name) (fd : FunDecl) : Bool :=
  let sig := funSig fd false
  sig.origin.isNone && sig.result == .bool && sig.params.length == 2 &&
    sig.params.all fun p => p.conv == .read && match p.ty with
      | .struct u => heldStruct u == s
      | _ => false

/-- A raising method cannot implement a nonraising comparison. -/
def traitComparison (s : Name) (fd : FunDecl) : Bool :=
  !fd.raises && comparisonShape s fd

/-- Comparable requires an implementation of strict order. A method with
the wrong operand count has its own error at signature resolution. -/
def checkComparable (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if sd.trait || !namesOneOf prog ["Comparable"] (prog.structs.length + 1) sd.conformances then return
  unless sd.methods.any (fun fd => baseName fd.name == "__lt__" && traitComparison sd.name fd) do
    throw (.traitConformance sd.name "Comparable")

/-- The synthesized methods follow all source members. Their bodies use
the trait requirements, so check the latter before checking those bodies. -/
def suppliedMethod (sd : StructDecl) : Member → Bool
  | .method j => sd.methods[j]?.any suppliedComparison
  | _ => false

/-- Iteration over a list requires a copyable element, even when the
element's equality borrows it (#1178). -/
def iterationErrors (prog : Program) (m : Name) (u : Ty) (t : Ty := .list u) : List InstEvent :=
  if copyingOf prog u == .none then [.fail (.violatedConstraint t m)]
  else []

/-- A search calls the element's equality. Sequence equality compares
its elements with inequality, as derived equality does its fields, and
borrows even noncopyable elements (#1397). -/
def equalityEvents (prog : Program) (m : Name) : Ty → List InstEvent
  | .struct s => [.call (methodCallee s m)]
  | .list u | .array u _ => equalityEvents prog "__ne__" u
  | _ => []

/-- Instantiating a search requires the element's equality and, for a
list, iteration except for `index`. An array's search borrows even noncopyable elements.
The equality of two lists or arrays of structs requires that of their elements. -/
def searchEvents (prog : Program) (m : Name) (t : Ty) : List InstEvent :=
  if (listEquality? m).isSome && holdsCompared t then equalityEvents prog "__eq__" t else
  match t with
  | .list u =>
    if m == "__iter__" then iterationErrors prog m u
    else if listMethodName m == "index" then equalityEvents prog "__eq__" u
    else if m == "count" || m == "__contains__" then
      equalityEvents prog "__eq__" u ++ iterationErrors prog m u
    else []
  | t@(.array u _) => if m == "__contains__" then equalityEvents prog "__eq__" u else
    if m == "$iterate" || m == "$reverse" then iterationErrors prog m u t else []
  | .listIter u (.view _) =>
    if searchesView m then
      equalityEvents prog (if m == "__contains__" then "__eq__" else "__ne__") u
    else []
  | _ => []

/-- Reflection bodies for derived equality. Only a reached call to the
internal field comparison checks the fields. The requirements belong
to that body, followed by its calls, latest first. -/
def derivedEqualities (prog : Program) :
    List (Name × Thunk (Except CheckError (List InstEvent))) :=
  prog.structs.filterMap fun sd =>
    if !equatable prog (.struct sd.name) then none else
    some (methodCallee sd.name fieldEquality, Thunk.mk fun _ => do
      unless sd.fields.all (fun (_, t) => equatable prog t) do
        throw (.traitConformance sd.name "Equatable")
      pure (sd.fields.reverse.flatMap fun (_, t) => equalityEvents prog "__ne__" t))

/-- Whether the method `d`, a default of a trait, is what each call of the
method `fd` of the struct runs, since the two differ only in that `fd` raises. One
whose parameters have other names takes a call that gives them (`ownMismatch`). -/
def displaces (d fd : FunDecl) : Bool :=
  fd.raises && !d.raises && d.result == fd.result &&
    d.params.map (fun p => (p.name, p.conv, p.ty)) == fd.params.map fun p => (p.name, p.conv, p.ty)

end MojoGrimoire.Check
