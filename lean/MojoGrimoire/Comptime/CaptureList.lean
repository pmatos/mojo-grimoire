import MojoGrimoire.Parse.LibraryValues
import MojoGrimoire.Comptime.Expression

/-!
What the capture list of a function inside another captures (#937).

The entries are read in order, then the variables that the default takes: those
that the body uses and no entry names, in the order of their first use
(`tests/sweep/closures/README.md`, points 2 and 3).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether a value of the type `t` is trivial: a move leaves the variable as
it was. -/
def isTrivial (prog : Program) : Ty → Bool
  | .num _ | .bool => true
  | .fn _ r _ => (appliedGeneric? r).isNone
  | .struct s => (findStruct prog s).any fun sd => sd.registerPassable || sd.conformances.contains trivialTrait
  | _ => false

/-- How a closure captures a variable: by a reference that only reads it or
that may change it, by a copy, or by a move. -/
inductive Way where
  | imm
  | mut
  | copy
  | move
  deriving DecidableEq

/-- Whether the closure refers to the variable. -/
def Way.refers (w : Way) : Bool := w == .imm || w == .mut

/-- A variable that a closure captures: its name, how, the place where it
stands in the function around the closure, and its type. -/
structure Captured where
  name : Name
  way : Way
  place : Place
  ty : Ty

/-- Whether the place `p` is a variable that the function being read refers to,
as a closure, or a part of one. -/
def isReferred (p : Place) : M Bool := do
  let st ← get
  let key := (st.reading.head?.map (·.place st.out)).getD ""
  pure (((st.passes.lookup key).getD []).any (·.param == rootOf p))

/-- What may be done with the variable at the place `p` in the function around
`sc`. One that this function refers to, as a closure, is not its own. -/
def holdHere (sc : Scope) (p : Place) : M Hold := do
  let h := holdOf (← get).out sc.within (sc.wrap []) 1000 p
  pure (if h == .owned && (← isReferred p) then .changing else h)

/-- Whether the place `p` is a parameter of the function around `sc` that takes a
value of the type `ty` as a copy of its own, which is no place in memory. What a
closure only reads of such a parameter is one too. This is a question of the
types that the program declares, and not of those that a generic one stands for. -/
def isPassedByValue (sc : Scope) (p : Place) (ty : Ty) : M Bool := do
  let st ← get
  pure (st.checking && (byValueIn st.out ty || ty.vector?.isSome) &&
    sc.within.params.any fun a => p == .var a.name && a.conv == .read)

/-- Whether a capture by `var` copies a value of the type `t`. A view of a text is copied too, where a
constant that is one makes no value. -/
def copiedByCapture (prog : Program) (t : Ty) : Bool := isTextSpan t || madeImplicitly prog t

/-- The variable `x`, captured as the word `mode` of the list says. -/
def capture (sc : Scope) (mode x : Name) : M Captured := do
  let some m := sc.names.lookup x | do
    let file := (← get).source
    let declared := file.funs.any (·.name == x) && !Parse.isLibraryValue x || file.structs.any (·.name == x)
    reject sc (if declared then .invalidCapture x else .unknownVariable x)
  let p ← match m with
    | .dynamic => pure (.var x)
    | .held p => pure p
    | .uncaptured => reject sc (.notCaptured x)
    | _ => reject sc (.invalidCapture x)
  let some ty ← typeOf sc (.place p) | reject sc (.invalidCapture x)
  let ty := settledTy ty
  if (mode == "ref" || mode == "mut") && (← isPassedByValue sc p ty) then reject sc (.immutablePlace p)
  let hold ← holdHere sc p
  let way : Way ← match mode with
    | "imm" => pure .imm
    | "ref" => pure (if hold == .fixed then .imm else .mut)
    | "mut" => do
      if hold == .fixed then reject sc (.immutablePlace p)
      pure .mut
    | "var" => do
      -- The closure would have to keep alive what the value leads to.
      if ty matches .listIter _ (.view _) | .listIter _ (.pointer ..) | .listIter _ (.held ..) then
        unless isTextSpan ty do outside "a closure that holds a view or a pointer"
      if !copiedByCapture (← get).out ty then reject sc (.implicitCopy ty)
      pure .copy
    | "var^" => do
      if hold == .fixed then reject sc (.transferFromBorrowed p)
      let origin := referredPlace (sc.wrap []) 100 p
      if (origin != p || (← isReferred p)) && !isTrivial (← get).out ty then
        addMove sc p
        return { name := x, way := .move, place := origin, ty }
      pure .move
    | _ => reject sc (.invalidCapture s!"{mode} {x}")
  pure { name := x, way, place := p, ty }

/-- The variables that the capture list `cs` captures for a body that uses the
names `uses`. -/
def capturedBy (sc : Scope) (cs : List Capture) (uses : List Name) : M (List Captured) := do
  let mut all : List Captured := []
  let mut other : Option Name := none
  for c in cs do
    match c.target with
    | none =>
      if other.isSome then reject sc (.duplicate c.mode)
      other := some c.mode
    | some (.place (.var x)) =>
      if all.any (·.name == x) then reject sc (.duplicate x)
      all := all ++ [← capture sc c.mode x]
    | some _ => reject sc (.invalidCapture c.mode)
  if let some mode := other then
    for x in uses.eraseDups do
      if !all.any (·.name == x) && (sc.names.lookup x).any (·.isVariable) then
        all := all ++ [← capture sc mode x]
  pure all

/-- Whether the declared type `t` is `RegisterPassable`, by its declaration, by the bounds of a type parameter or by
one of the claims `facts`. A tuple, an optional value and a `Variant` are when all that they hold is. -/
def registerType (facts : List Claim) : Nat → Ty → M Bool
  | 0, _ => pure false
  | n + 1, t => do
    if let .fn ps r _ := writtenTy t then
      if (appliedGeneric? r).any ["Tuple", "Optional", "Variant"].contains then return ← ps.types.allM (registerType facts n)
    let st ← get
    match t with
    | .struct a =>
      -- A bound says so everywhere, and a claim only where it is known.
      if isArchetype st.out a && (st.widened.contains (a, registerTrait) || !meets st t registerTrait) then
        return !facts.isEmpty && proved? (withParents st facts) (.fact s!"conforms_to({a}, {registerTrait})") == some true
      pure (meets st t registerTrait)
    | _ => pure (meets st t registerTrait)

/-- Whether the closure named `x` with the body `body` and the captures `cs`, in the scope `sc`, is held
in registers, when the declared type of each variable is `RegisterPassable`, and whether the types say
so without a claim. The checks of the declaration tell that, and not the type that stands for a type
parameter in a copy. What is known of a variable that the closure refers to is what is known where it is declared. -/
def heldInRegisters (sc : Scope) (x : Name) (body : List Stmt ⊕ Expr) (cs : List Captured) : M (Bool × Bool) := do
  let st ← get
  let b : List Stmt := body.elim id fun e => [.expr e]
  if !st.checking then
    if let some (_, _, known) := st.closureKinds.find? fun (y, c, _) => y == x && c == b then return (known, known)
  let known ← cs.allM fun v =>
    registerType (if v.way.refers then (sc.factsOf? (placeRoot v.place)).getD st.bodyFacts else sc.facts) 10 v.ty
  let plain ← if known then cs.allM (registerType [] 10 ·.ty) else pure false
  if st.checking && cs.any fun v => (Ty.structNames (writtenTy v.ty)).any (isArchetype st.out) then
    modify fun st => { st with closureKinds := (x, b, known) :: st.closureKinds }
  pure (known, plain)

end MojoGrimoire.Comptime
