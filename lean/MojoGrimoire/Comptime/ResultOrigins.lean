import MojoGrimoire.Comptime.Taken

/-!
The origin of the reference that a function inside another returns,
`def f() {mut x} -> ref[x] Int` (#937).

It names the variable of the function around it. A closure that refers to that
variable returns a reference to it, whatever its type, and one that names it in
its capture list by `imm` returns a reference through which nothing can change.
So does one whose default captures by `imm` a parameter that cannot be changed.
Any other closure has no such variable: one that holds a copy, one whose
default captures a variable by `imm`, or one that does not capture it
(`tests/sweep/closures/README.md`, point 7). The name then stands for a
variable that its body cannot reach.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The variables of the function around `sc` that the origin of the result
names, for the head `h` of a function inside it. -/
def outerNames (sc : Scope) (h : NestedHead) : List Name :=
  (originRoots (h.origin.getD [])).eraseDups.filter fun x =>
    !h.params.any (·.name == x) && (sc.names.lookup x).any (·.isVariable)

/-- Rejects a name in the origin of the result that nothing declares. -/
def knownOrigins (sc : Scope) (h : NestedHead) : M Unit := do
  let file := (← get).source
  for x in originRoots (h.origin.getD []) do
    unless h.params.any (·.name == x) || h.brackets.any (·.name == x) || isOpenRoot x || untrackedResults.contains x ||
        (sc.names.lookup x).isSome || Check.declaresName file x do
      reject sc (.unknownVariable x)

/-- Whether the closure with the captures `cs`, listed as `list`, returns
references to the variable `x`, which it refers to. By a default `imm` it does
so only where the function around `sc` takes `x` as a parameter that it cannot
change. -/
def refersTo (sc : Scope) (list : List Capture) (cs : List Captured) (x : Name) : Bool :=
  cs.any fun v => v.name == x && match v.way with
    | .mut => true
    | .imm => list.any (·.target == some (.place (.var x))) ||
        sc.within.params.any fun a => v.place == .var a.name && (a.conv == .read || a.conv == .ref)
    | _ => false

/-- The variables that the origin of the result names and that the closure with
the captures `cs`, listed as `list`, does not refer to. -/
def unreached (sc : Scope) (h : NestedHead) (list : List Capture) (cs : List Captured) : M (List Captured) :=
  ((outerNames sc h).filter (!refersTo sc list cs ·)).mapM (capture sc "imm")

/-- The name of the parameter that takes the variable `x` for the origin of the
result alone. -/
def awayName (x : Name) : Name := x ++ "__away"

/-- The parameters for the variables `away`, which only the origin names. -/
def takenAway (sc : Scope) (away : List Captured) : List Taken :=
  away.map fun c =>
    { param := awayName c.name, conv := .ref, ty := c.ty, place := c.place
      target := referredPlace (sc.wrap []) 100 c.place }

/-- The origin of the result of the closure with the head `h` and the captures
`cs`, by the names of its parameters. -/
def resultOrigin (sc : Scope) (h : NestedHead) (cs away : List Captured) : Option (List OriginPart) := do
  let os ← h.origin
  let outer := outerNames sc h
  pure <| os.map fun o => Id.run do
    if !outer.contains o.root then return o
    if away.any (·.name == o.root) then return { o with root := awayName o.root }
    let some v := cs.find? (·.name == o.root) | return o
    if v.way != .imm then return { o with root := hiddenFor cs o.root }
    return { root := hiddenFor cs o.root, steps := o.steps ++ [.mut false] }

/-- The origins of the parameters for the variables `taken`. A variable has one
whatever its type, unlike a `mut` parameter, unless the closure has its value alone. -/
def originMarkers (taken : List Taken) : List (Name × List OriginPart) :=
  (taken.filter (·.conv != .read)).map fun t => (t.param, [⟨openRoot t.param, []⟩])

/-- The statements `body` of a closure with the head `h`. The call of a closure that is declared
`raises`, whatever it raises, gives a value: a reference as its result is an error after those of
the body (#1918). -/
def withRaisingResult (sc : Scope) (h : NestedHead) (body : List Stmt) : M (List Stmt) := do
  if h.origin.isNone || !h.raises.written then return body
  pure (body ++ [.expr (← erroneous sc (.typeMismatch h.result h.result))])

end MojoGrimoire.Comptime
