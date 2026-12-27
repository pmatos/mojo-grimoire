import MojoGrimoire.Parse.Initializers

/-!
When the index of a subscript read late is converted (#1582).

In `d[1] + f()`, where the getter of `d` takes a struct with an `@implicit` initializer by value,
the getter runs after `f`, and so does the conversion of `1`, which is part of the getter's call.
The setter that stores the element back converts the index again. A getter that takes its index by
`ref` needs a place, so there the index is converted in its turn, once.

A method of the struct that the index converts to, `__later__`, makes the conversion. Its call is
read late, as a subscript is.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The method that makes the conversion of the initializer `c`, the one of index `i`, of the struct `s`. -/
def laterMethod (s : Name) (c : Candidate) (i : Nat) : Option FunDecl :=
  match c.fd.params with
  | [prm] =>
    let arg := if prm.conv == .owned then .transfer (.var prm.name) else .place (.var prm.name)
    if prm.conv == .read || prm.conv == .owned then
      some { c.fd with name := overloadName laterName i, result := .struct s, body := [.ret (some (.call c.name [arg]))] }
    else none
  | _ => none

/-- The conversions of the struct `sd` that can be made late, as methods. -/
def laterMethods (prog : Program) (sd : StructDecl) : List FunDecl :=
  if sd.implicitInits.isEmpty || sd.trait || sd.archetype then [] else
  (initCandidates prog sd).filterMap fun c =>
    if c.implicit then laterMethod sd.name c ((overloadIndex c.name).getD 0) else none

/-- Whether the struct has a getter and a setter of subscripts. -/
def hasLateSubscripts (sd : StructDecl) : Bool :=
  ["__getitem__", "__setitem__"].all fun m => sd.methods.any (baseName ·.name == m)

/-- The program `prog` with the conversions that a subscript read late may make (`laterMethods`). -/
def withLater (prog : Program) : Program :=
  if !prog.structs.any hasLateSubscripts && prog.generics.isEmpty then prog else
  { prog with structs := prog.structs.map fun sd =>
      let ms := laterMethods prog sd
      if ms.isEmpty then sd else { sd with methods := sd.methods ++ ms, statics := sd.statics ++ ms.map (·.name) } }

/-- The index `e` of a subscript read late, inferred from one of the type `t` for the parameter
`prm` of its getter, converted when the getter is called if a conversion makes it. -/
def laterIndex (prog : Program) (prm : Option Param) (t : Option Ty) (e : Expr) : Expr :=
  match e, prm with
  | .call f [a], some prm =>
    match findStruct prog (baseName f) with
    | some sd =>
      let m := overloadName laterName ((overloadIndex f).getD 0)
      if (prm.conv == .read || prm.conv == .owned) && t != some (.struct sd.name) && sd.statics.contains m
      then .call (methodCallee sd.name m) [a] else e
    | none => e
  | _, _ => e

/-- The several indices `es` of a subscript read late, inferred from some of the types `ts` for the
parameters `prms` of its getter, each as `laterIndex` gives it. -/
def laterIndices (prog : Program) : List Param → List (Option Ty) → List Expr → List Expr
  | prm :: prms, t :: ts, e :: es => laterIndex prog (some prm) t e :: laterIndices prog prms ts es
  | _, _, es => es

end MojoGrimoire.Parse
