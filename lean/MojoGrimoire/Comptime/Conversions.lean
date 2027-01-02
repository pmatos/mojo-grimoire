import MojoGrimoire.Comptime.Construct

/-!
The initializers that conversions ask for (#1917).

A value converts to a struct by an `@implicit` initializer with parameters in
brackets when exactly one of these takes it, as a call with this value would
choose among them (`tests/sweep/variadic-overloads/README.md`). The type of the
value is known only when the program is inferred, so this runs until inference
asks for no more (`MojoGrimoire.Parse.openConversion?`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of the value that is converted where an initializer is chosen for it. -/
def convertedName : Name := "$from"

/-- What stands for the value of the type `u` that is converted, with its scope: a variable, a literal
itself (`literalAsked?`), or for a function the name of one with this type, since a variable that holds a
function never converts. -/
def convertedValue (u : Ty) (sc : Scope) : M (Expr × Scope) := do
  let out := (← get).out
  if let some e := askedLiteral? u then return (e, sc)
  if u matches .fn .. then
    if let some fd := out.funs.find? fun fd =>
        Check.functionTy out fd == u && out.funs.countP (·.name == fd.name) == 1 then
      return (.place (.var fd.name), sc)
  pure (.place (.var convertedName), { sc with
    names := [(convertedName, .dynamic)], within := { sc.within with params := [⟨.owned, convertedName, u⟩] } })

/-- Declares the initializer of the struct `x` of the program that converts a
value of the type `u`, or records that none does. -/
def convertBy (r : Reader) (x : Name) (u : Ty) : M Unit := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let names := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let source := (← get).source
  let inits := initSignatures source sd
  let rivals := inits.zipIdx.filterMap fun ((fd, sig), i) =>
    if sig == {} || !sd.implicitInits.contains i then none else
    some ({ index := i, key := overloadName (s ++ ".__init__") i, params := (withSelf s fd).params.tail, sig, skipped := 1 } : Rival)
  let (from_, sc) ← convertedValue u { names := [], within := declScope x }
  let args : List Expr := [from_]
  let bind (c : Rival) : M (List (Name × Meaning)) := do
    let all := ((inits[c.index]?).map (·.1.params)).getD c.params
    let .ok given := filledBy source c.key all args | reject sc (.noMatchingInit (.struct x))
    bindParams r sc s c.sig names [] fun f => inferCall r sc { names, within := declScope s } c.key all args given f
  let tell (entry : Name × Expr) : M Unit := modify fun st => { st with
    out := { st.out with defaults := st.out.defaults.map fun (k, ds) => (k, if k == openInitsKey x then ds ++ [entry] else ds) } }
  match ← chooseRival r sc x rivals names args bind with
  | .error g => tell (if isAmbiguousName g then tiedEntry u else refusedEntry u)
  | .ok c =>
    let tag ← requestInit r x c.index (← bind c)
    unless (← hiddenArgs (x ++ "." ++ tag)).isEmpty do
      outside "a conversion of a closure that refers to variables"
    -- One for a literal converts no other value.
    if (askedLiteral? u).isSome then return ← tell (madeEntry tag u)
    let out := (← get).out
    let structs := out.structs.map fun of => if of.name != x then of else
      let at_ := (writtenInits of).findIdx fun fd => fd.params.any (·.name == tag)
      if of.implicitInits.contains at_ then of else { of with implicitInits := of.implicitInits ++ [at_] }
    modify fun st => { st with out := { st.out with structs } }

/-- Declares the initializers for all conversions of the program, and of the
functions `beside` it, by `@implicit` initializers with parameters in brackets.
`read` reads the bodies of what a round adds, and `last` are the conversions of the round
before. -/
def settleConversions (r : Reader) (beside : List FunDecl) (read : M Unit) (fuel : Nat) (last : List (Name × Ty) := []) :
    M Unit :=
  match fuel with
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let out := (← get).out
    if out.structs.all (!·.implicitInits.contains openInitPlace) then return
    let asked := askedConversions (inferRaw { out with funs := out.funs ++ beside, order := [] })
    if asked.isEmpty then return
    if asked.any last.contains then outside "a conversion by an initializer that takes another type"
    asked.forM fun (x, u) => convertBy r x u
    read
    settleConversions r beside read n asked

/-- Declares the initializers for the conversions of the expression `e`, which
is computed at compile time where the type `t` is expected. -/
def settleConversionsOf (r : Reader) (t : Ty) (e : Expr) (read : M Unit) : M Unit :=
  let asked : FunDecl := { declScope askedVariable with body := [.decl askedVariable t (some e)] }
  settleConversions r [asked] read roundLimit

/-- The type as which the constant `e` is evaluated where a `t` is expected. A call that gives a
`StaticString` runs, as that of any function does, and a `String` converts to one. -/
def evaluatedAt (sc : Scope) (t : Ty) (e : Expr) : M Ty := do
  if !isStaticString t then return t
  pure (if (← typeOf sc e) == some .string then .string else staticText)

end MojoGrimoire.Comptime
