import MojoGrimoire.Comptime.CaptureList
import MojoGrimoire.Comptime.Parameters

/-!
What a closure refers to (#937): the variables that its capture list names, and
those that the closures among its captures refer to. Each is a parameter of its
method `__call__` (`tests/sweep/closures/README.md`, points 3 to 7).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name that stands for the type of `x` in the declaration of a
closure. -/
def typeName (x : Name) : Name := "type__of__" ++ x

/-- The result of a `lambda` with parameters in brackets and the body `e`, whose type is `t` where nothing is known of
these: a type that may name one of them is that of `e` in each call, as if it were written so (D-0040). -/
def resultOf (t : Ty) (e : Expr) : Ty :=
  if isGround t then settledTy t else .struct s!"{typeOfWord}({Print.exprText 0 e})"
where
  /-- Whether the type `t` can name no parameter. -/
  isGround : Ty → Bool
    | .num _ | .bool | .str _ | .string | .noneType => true
    | .list t => isGround t
    | _ => false

/-- The name of the parameter for the variable `x`: the receiver of the method
around a closure is not that of the closure. -/
def paramFor (x : Name) : Name := if x == "self" then "self__c" else x

/-- The name of the parameter for the variable `x` among the captures `cs`. Where one of them is a pointer, a call of the
closure tells what the closure refers to from its arguments (`isCapturedName`). -/
def hiddenFor (cs : List Captured) (x : Name) : Name :=
  if cs.any fun c => !(originsIn c.ty).isEmpty then capturedName x else paramFor x

/-- A variable that a closure refers to, itself or through a closure that it
captures: the parameter that takes it, and its place in the function around
the closure, also where a `ref` name in it stands for another (`target`). -/
structure Taken where
  param : Name
  conv : Conv
  ty : Ty
  place : Place
  target : Place

/-- Adds the variable `t` to those that a closure takes, once for each place,
and gives the name of its parameter. -/
def addTaken (ts : List Taken) (t : Taken) : List Taken × Name :=
  match ts.find? (·.target == t.target) with
  | some old =>
    (ts.map fun u => if u.param == old.param && t.conv == .mutable then { u with conv := .mutable } else u, old.param)
  | none => (ts ++ [t], t.param)

/-- What a closure with the captures `cs` takes at each call, and for each
closure among them, where what this one refers to stands in the body. When
`apart` holds, what the closures among them change is taken once more beside
what `cs` names, which `imm` lets the body only read. -/
def takenBy (sc : Scope) (cs : List Captured) (apart : Bool := false) : M (List Taken × List (Name × List Place)) := do
  let target := referredPlace (sc.wrap []) 100
  let mut ts : List Taken := []
  for c in cs do
    if c.way.refers then
      let byValue ← isPassedByValue sc c.place c.ty
      let conv : Conv := if c.way == .mut then .mutable else if byValue then .read else .ref
      ts := (addTaken ts { param := hiddenFor cs c.name, conv, ty := c.ty, place := c.place, target := target c.place }).1
  let mut inner : List (Name × List Place) := []
  let st ← get
  for d in (← cs.flatMapM (closuresOf ·.ty)).eraseDups do
    -- A closure that owns all that it captured refers to nothing, wherever it is.
    let owned := (st.closures.lookup d).any (·.isEmpty)
    let some places := if owned then some [] else st.refs.lookup d
      | outside "a closure whose variables are not known where another captures it"
    let mut ps : List Place := []
    for ((x, conv, ty), place) in ((st.closures.lookup d).getD []).zip places do
      let t : Taken := { param := hiddenFor cs s!"{baseOf x}__of{ts.length}", conv, ty, place, target := target place }
      let (ts', y) := if apart && conv == .mutable then (ts ++ [t], t.param) else addTaken ts t
      ts := ts'
      ps := ps ++ [.var y]
    inner := inner ++ [(d, ps)]
  pure (ts, inner)
where
  /-- The name of the variable that the parameter `x` takes. -/
  baseOf (x : Name) : Name := ((x.splitOn "$").headD x |>.splitOn "__").headD x

/-- The struct `heldReference`. -/
def heldReferenceDecl : StructDecl :=
  { name := heldReference, fields := [], copying := .implicit, fieldwiseInit := false
    init := some { name := "__init__", params := [⟨.out, "self", .struct heldReference⟩], result := .noneType, body := [.pass] }
    deinit := none, methods := [], registerPassable := true, conformances := [trivialTrait] }

/-- Adds the struct of a captured reference to the program, once. -/
def declareHeldReference (r : Reader) : M Unit := do
  if (← get).source.structs.any (·.name == heldReference) then return
  modify fun st => { st with
    envs := (heldReference, {}) :: st.envs
    source := Program.indexed { st.source with structs := st.source.structs ++ [heldReferenceDecl] } }
  let _ ← requestStruct r heldReference []

end MojoGrimoire.Comptime
