import MojoGrimoire.Check.Overloads
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.Dispatch

/-!
The initializers of a struct that declares several.

A construction `S(…)` chooses among them as a call of an overloaded function
does (#417, #1405). The last one written keeps the name of the struct, and
each other stands under an overload name of it (`StructDecl.variant`). One
declared `@implicit` also makes a value of its struct from a value of the
type that it takes, where the struct is expected (#1753).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The members `ms` of a struct with `n` methods, with the `k` initializers
before the last one, which follow those methods, right before the last one. -/
def withInits (n k : Nat) (ms : List Member) : List Member :=
  ms.flatMap fun m => if m == .init then (List.range k).map (.method <| n + ·) ++ [m] else [m]

/-- The program `prog` with each initializer before the last one of its
struct a method under the overload name of `__init__` that has its number,
which a construction finds there (`StructDecl.variant`). -/
def renameInits (prog : Program) : Program :=
  { prog with
    structs := prog.structs.map fun sd =>
      { sd with methods := sd.methods ++ sd.earlierInits.mapIdx fun i fd =>
          { fd with name := overloadName fd.name (i + 1) } }
    order := prog.order.map fun
      | .struct i ms => .struct i ((prog.structs[i]?).elim ms fun sd =>
          withInits sd.methods.length sd.earlierInits.length ms)
      | d => d }

/-- The initializers that a construction of the struct `sd` chooses among,
like a free call (#1405), in the order written and then the one that
`@fieldwise_init` synthesizes: each gives the struct. The last written one
keeps the bare name, and any other takes an overload name
(`StructDecl.variant`). The synthesized one ranks fields passed by value as
`imm`, the rest as `var`. Only the cases of an `enum` or a `union` call the
one that takes its hidden fields (#1810). -/
def initCandidates (prog : Program) (sd : StructDecl) : List Candidate :=
  let written (name : Name) (fd : FunDecl) : Candidate :=
    ⟨name, { fd with params := fd.params.tail, result := .struct sd.name }⟩
  let earlier := sd.earlierInits
  let last := if sd.init.isSome then earlier.length + 1 else 0
  let name := overloadName sd.name last
  let ps := sd.fields.map fun (x, t) => Param.mk (if byValueIn prog t then .read else .owned) x t
  earlier.mapIdx (fun i fd => written (overloadName sd.name (i + 1)) fd) ++
    sd.init.toList.map (written sd.name) ++
    if synthesizesFieldwise sd && !sd.fields.any (·.1 == tagField) then [⟨name, ⟨name, ps, .struct sd.name, [], none, false⟩⟩] else []

/-- Whether the struct `sd` takes the initializer without arguments from
`Defaultable` (#1333): the program declares it, it conforms to that trait and declares none such, nor has
it by `@fieldwise_init` without fields. -/
def derivesInit (prog : Program) (sd : StructDecl) : Bool :=
  !sd.trait && !sd.archetype && !isAppliedName sd.name && conformsTo prog (.struct sd.name) "Defaultable" &&
    !(sd.earlierInits ++ sd.init.toList).any (·.params.length == 1) &&
    !(sd.fieldwiseInit && sd.fields.isEmpty)

/-- The construction `S()` of a struct that `Defaultable` can give no
initializer, since a field's type is not `Defaultable`: a constraint that does
not hold (`unmetMark`). -/
def underivedInit? (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let sd ← prog.structs.find? (·.name == f)
  guard (derivesInit prog sd && !sd.fields.all (conformsTo prog ·.2 "Defaultable"))
  -- The arguments of any other construction are typed once, where it is chosen.
  guard args.get.isEmpty
  return (.call (unmetMark ++ "Defaultable") [], some (.struct f))

/-- The initializer that converts a value of the type `u` to the type `t`,
by the name that a construction calls it by, with the parameter that takes
the value and the default values of the others. -/
def implicitInit? (prog : Program) (u t : Ty) : Option (Name × Param × List Expr) := do
  let .struct s := t | none
  let sd ← findStruct prog s
  guard (!sd.implicitInits.isEmpty)
  let u := if u matches .str _ then .string else u
  let (c, i) ← (initCandidates prog sd).zipIdx.find? fun (c, i) =>
    sd.implicitInits.contains i && c.fd.params.head?.any (·.ty == u)
  pure (c.name, ← c.fd.params.head?,
    defaultValues prog (overloadName (s ++ ".__init__") i) c.fd.params.tail)

/-- The inferred value `r` converted to the type `t` by an initializer of
that type (`implicitInit?`), if one converts it. The initializer borrows a
transfer that its parameter does not take. -/
def converted? (prog : Program) (t : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let (name, prm, rest) ← implicitInit? prog (← r.2) t
  let e := (given prm.ty r).1
  let e := if prm.conv == .owned then e else borrowedTransfer e
  pure (.call name (e :: rest), some t)

end MojoGrimoire.Parse
