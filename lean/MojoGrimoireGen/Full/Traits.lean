import MojoGrimoireGen.Full.Raising

/-!
The traits of the generator over the whole subset (#1793): traits of the
program, the methods with which its structs meet them, and the type
parameters of its generic functions.

A program declares the trait `K0`, and sometimes `K1`, which may inherit
it. Each asks for one or two methods and may give a default for one more.
A method takes one number or `Bool` beside its receiver, which it reads,
changes, or does not have, when it is static; a reading or a static one
gives a number or a `Bool`. Every body starts with a `print` of its
struct's or trait's name and its own, so that the output shows which one
a call ran. A struct that conforms has a method for each requirement, and
sometimes one in place of a default. A body reads its parameter and the
fields of `self`, and calls the methods of structs declared before, and a
default those that its trait has before it, so that no call is on a cycle.

A generic function has one or two type parameters, each bound by a trait
of the program and by those of the prelude that let its body copy, print,
or own a value. In its body a type parameter is a struct with no fields
and only the methods of its bound (`Env.structs`), of which only an
existing value is copied or moved. A call takes any struct of the program
that meets the bounds, or a type parameter of the function it stands in,
and names it when there is one, `f[S](…)`, or lets it be inferred.

Two shapes are left out because the model is behind on them
(`tests/sweep/traits/`): a static method that a default calls through
`Self` (`a_default_self_static`); and more than one type argument written,
which is outside the subset. A generic function holds no `try`, whose
restrictions (`Raising`) are put in terms of the fields that a type
parameter does not have.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- A method of a trait, whose name `pre` starts, for a program of the
features of `env`. -/
def genMethodInfo (env : Env) (pre : String) (default : Bool) : G MInfo := do
  let receiver ← weighted [(3, pure Receiver.read), (2, pure .mutable),
    (if default then 0 else 1, pure .static)] (pure .read)
  let verb := match receiver with
    | .read => "ask"
    | .mutable => "set"
    | .static => "make"
  let arg ← pick (.int :: env.scalars) .int
  let result ← if receiver == .mutable then pure Ty.noneType else pick (.int :: env.scalars) .int
  let raises ← if env.features.raising then chance 1 4 else pure false
  pure { name := s!"{verb}{pre}", receiver, arg, result, raises, default }

/-- The declaration of the method `m` for the type `owner`, a struct or a
trait, whose value `self` is. Its body prints which one it is, raises under
a test of its parameter when it may, and changes a part of `self` or gives
a value; it calls nothing that is not in `env`. -/
def genMethod (env : Env) (sh : Shape) (owner : Name) (m : MInfo) : G FunDecl := do
  let self : Param := ⟨if m.receiver == .mutable then .mutable else .read, "self", .struct owner⟩
  let d : Param := ⟨.read, "d", m.arg⟩
  let params := if m.receiver == .static then [d] else [self, d]
  let var (p : Param) : Var :=
    { name := p.name, ty := p.ty, mutable := p.conv == .mutable, pinned := true }
  let sh := { sh with exprDepth := 1 }
  let place : Expr := .place (.var "d")
  let body : GC (List Stmt) := do
    let shown := Stmt.print [.str s!"{owner}.{m.name}", place]
    let test : Expr := if m.arg == .bool then place
      else .binary .lt place (if m.arg == .string then .str "b" else .int 3)
    let raised := if m.raises then [Stmt.ifElse test [raiseError s!"{owner}.{m.name}"] []] else []
    let rest ← if m.receiver == .mutable then
        pure ((← firstOf [assignPart env sh, setterStmt env sh, traitStmt env sh]).getD [])
      else do pure [.ret (some (← genE env m.result sh.exprDepth))]
    pure (shown :: raised ++ rest)
  let (ss, _) ← body.run
    { vars := params.reverse.map var, raises := m.raises, sums := false }
  pure ⟨m.name, params, m.result, ss, none, m.raises⟩

/-- The trait `K{i}`, which may inherit the last one of `env`. -/
def genTrait (env : Env) (sh : Shape) (i : Nat) : G (StructDecl × TInfo) := do
  let name := s!"K{i}"
  let parent ← match env.traits.getLast? with
    | some t => do pure (if ← chance 3 4 then some t else none)
    | none => pure none
  let asked ← (List.range (← between 1 2)).mapM fun j => genMethodInfo env s!"{i}{j}" false
  let given ← if ← chance 1 2 then do pure [← genMethodInfo env s!"{i}2" true] else pure []
  let inherited := (parent.map (·.methods)).getD []
  -- As the type of a default's `self`, the trait has what comes before it.
  let known := (inherited ++ asked).filter (·.receiver != .static)
  let env := { env with structs := env.structs ++
    [{ name, fields := [], copying := .none, fieldwise := false, deinit := false, archetype := true,
       methods := known }] }
  let methods ← (asked ++ given).mapM fun m => do
    if m.default then genMethod env sh name m else do
      let fd ← genMethod { env with structs := [] } sh name m
      pure { fd with body := [.pass] }
  -- A trait names the type of its `self` `Self`.
  let methods := methods.map fun fd => { fd with params := fd.params.map fun p =>
    if p.name == "self" then { p with ty := .struct "Self" } else p }
  let decl : StructDecl :=
    { name, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none,
      methods, conformances := (parent.map (·.name)).toList, trait := true,
      required := asked.map (·.name),
      statics := (asked.filter (·.receiver == .static)).map (·.name) }
  pure (decl, { name, methods := inherited ++ asked ++ given,
                met := (parent.map (·.met)).getD [] ++ [name] })

/-- Whether a value of the type `t` is written by `print`: a printable one,
or a struct that conforms to `Writable`. -/
def Env.writes (env : Env) (t : Ty) : Bool := printable t || match t with
  | .struct s => (env.struct? s).any (·.writable)
  | _ => false

/-- The struct `si` made to conform to a trait of `env`, two times in three,
and to `Writable`, half of the time when each of its fields is written. -/
def conform (env : Env) (sh : Shape) (si : SInfo) : G SInfo := do
  if env.traits.isEmpty then return si
  let writable ← if si.fields.all (env.writes ·.2) then chance 1 2 else pure false
  -- A struct meets `Movable` and `Deinitable` whether it names them or not.
  let named ← ["Movable", "Deinitable"].filterM fun _ => chance 1 2
  let si := { si with writable, conformances := named ++ if writable then ["Writable"] else [] }
  if ← chance 1 3 then return si
  let some t := env.traits[← below env.traits.length]? | pure si
  let own ← t.methods.filterM fun m => if m.default then chance 1 3 else pure true
  let env := { env with structs := env.structs ++ [si] }
  let impls ← own.mapM (genMethod env sh si.name)
  pure { si with impls, methods := t.methods, traits := t.met, conformances := si.conformances ++ [t.name] }

/-- A bound that the struct `si` meets: a trait that it conforms to, and
some of the traits of the prelude that it does. -/
def genBound (si : SInfo) : G Bound := do
  let trait ← if ← chance 5 6 then
      if si.traits.isEmpty then pure none else do pure si.traits[← below si.traits.length]?
    else pure none
  let copying ← pick [Copying.none, si.copying, si.copying] .none
  let copying ← if copying == .implicit && (← chance 1 3) then pure Copying.explicit else pure copying
  let writable ← if si.writable then chance 1 2 else pure false
  let owned ← chance 2 3
  pure { trait, copying, writable, owned }

/-- The type parameter `name` with the bound `b`, as a struct of the body
that it is a type parameter of. -/
def Bound.archetype (env : Env) (name : Name) (b : Bound) : SInfo :=
  let t := b.trait.bind fun k => env.traits.find? (·.name == k)
  { name, fields := [], copying := b.copying, fieldwise := false, deinit := false, archetype := true,
    methods := (t.map (·.methods)).getD [], traits := (t.map (·.met)).getD [],
    writable := b.writable, owned := b.owned }

/-- The traits that the bound `b` names, `AnyType` when it asks for
nothing. -/
def Bound.names (b : Bound) : List Name :=
  let ks := b.trait.toList ++ copyingTraits b.copying ++ (if b.writable then ["Writable"] else []) ++
    if b.owned then ["Movable", "Deinitable"] else []
  if ks.isEmpty then ["AnyType"] else ks

/-- The type parameters of a function, none half of the time or when no
struct conforms to a trait. -/
def genBounds (env : Env) : G (List (Name × Bound)) := do
  let sis := env.structs.filter fun si => !si.archetype && !si.traits.isEmpty
  if sis.isEmpty || (← chance 1 3) then return []
  let names := if ← chance 2 3 then ["T", "U"] else ["T"]
  names.filterMapM fun x => do
    match sis[← below sis.length]? with
    | some si => pure (some (x, ← genBound si))
    | none => pure none

/-- A parameter `p{j}` of the type parameter `x` with the bound `b`. -/
def genericParam (x : Name) (b : Bound) (j : Nat) : G Param := do
  let conv ← pick ([Conv.read, .read, .mutable] ++ if b.owned then [.owned, .owned] else []) .read
  pure ⟨conv, s!"p{j}", .struct x⟩

end MojoGrimoireGen.Full
