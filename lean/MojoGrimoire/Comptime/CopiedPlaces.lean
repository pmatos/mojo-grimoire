import MojoGrimoire.Comptime.Names

/-!
The variables that generic code copies and never moves (#2057).

A copy whose source dies is a move (`MojoGrimoire.Elab.LastMoves`), but not where the
type of the source is a type parameter, or a member of one: generic code is
settled for all types at once, and only `^` moves such a value
(`tests/sweep/generic-structs/README.md`). The functions of the program that runs
have the types of one call, so the pass that checks every declaration notes these
variables (`noteDeclared`, `noteOwn`), under what tells a body from others in both
passes, and the pass that follows a run gives them to each function of the
program (`Program.copied`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the program `p` knows only bounds of the type `t`. -/
def isBounded (p : Program) : Ty → Bool
  | .struct a => isArchetype p a
  | _ => false

/-- Notes that the function being read never moves the places `ps`. -/
def noteCopied (ps : List Place) : M Unit := modify fun st =>
  { st with out := { st.out with copied := ps.map (st.current, ·) ++ st.out.copied } }

/-- Notes the variable `x`, declared where the scope `sc` ends, if its type is a type
parameter. A program with no type parameter whose values are copied has none. -/
def noteDeclared (sc : Scope) (x : Name) : M Unit := do
  let out := (← get).out
  unless out.structs.any fun sd => sd.archetype && sd.copying == .implicit do return
  if let some t ← typeOf sc (.place (.var x)) then if isBounded out t then noteCopied [.var x]

/-- In the pass that checks every declaration, notes the parameters of the
function `fd` at `slot`, its result and the fields of `self` whose types are type
parameters. In the other, gives the function the places noted for its body. -/
def noteOwn (slot : Slot) (fd : FunDecl) : M Unit := do
  let st ← get
  if st.checking then
    let fields := ((slot.owner st.out).bind (findStruct st.out)).elim [] (·.fields)
    noteCopied <| (fd.params.filter (isBounded st.out ·.ty)).map (.var ·.name) ++
      (if isBounded st.out fd.result then [.var resultName] else []) ++
      (fields.filter (isBounded st.out ·.2)).map (.field (.var "self") ·.1)
  else
    let own := (st.source.copied.filter (·.1 == st.current)).map (slot.place st.out, ·.2)
    set { st with out := { st.out with copied := own ++ st.out.copied } }

/-- Whether `e` is a `X(copy=x)` where the type of the place `x` is a type parameter
where the function is declared. Alone in a statement it still makes a copy, where one
of a type that the function knows makes nothing (`MojoGrimoire.Parse.bindCalls`). -/
def copiesBounded (e : Expr) : M Bool := do
  let .call _ [a] := e | return false
  let st ← get
  let noted (p : Place) := st.source.copied.any (· == (st.current, p))
  return match splitKeyword a with
    | (some "copy", .place p) | (some "copy", .transfer p) => noted p
    | _ => false

end MojoGrimoire.Comptime
