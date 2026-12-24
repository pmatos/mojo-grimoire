import MojoGrimoire.Comptime.Members

/-!
Initializers with parameters in brackets of their own (#2057), as
`def __init__[T: Writable](out self, x: T)`.

A struct has one initializer that is its last and any number of earlier ones.
Those that calls of a generic one ask for come between them, so that the last
place is taken by one that no call fits
(`tests/sweep/generic-methods/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The struct that the one parameter of an initializer that no call may take
has: no value of a program is of it. -/
def noValueMark : Name := "NoValue__init"

/-- The initializer of the struct `s` that no call may take, which stands for that
at the index `k`: each has another number of parameters. -/
def closedInit (s : Name) (k : Nat) : FunDecl :=
  let values : List Param := (List.range (k + 1)).map fun i => ⟨.read, s!"value{i}", .struct noValueMark⟩
  ⟨"__init__", ⟨.out, "self", .struct s⟩ :: values, .noneType, stubBody, none, false⟩

/-- The key of the signature of the initializer at the index `k` of
`StructDecl.replacedInits` of `sd`. -/
def initKey (sd : StructDecl) (k : Nat) : Name :=
  signatureKey (some sd.name) "__init__" ((sd.replacedInits.take k).countP (·.name == "__init__"))

/-- The signature of the initializer at the index `k` of `sd.replacedInits`, if
it has parameters in brackets of its own. -/
def openInit? (p : Program) (sd : StructDecl) (k : Nat) : Option CtSig :=
  if (sd.replacedInits[k]?).any (·.name == "__init__") then (signature? p (initKey sd k)).filter (!·.params.isEmpty) else none

/-- The program `p` where each struct with an initializer that has parameters in
brackets has all of its own among the earlier ones, and last one that no call
may take (`closedInit`): the ones that a call asks for stand between them. -/
def withOpenInits (p : Program) : Program :=
  let moved (sd : StructDecl) : StructDecl :=
    let all := { sd with replacedInits := sd.replacedInits ++ sd.init.toList }
    if (List.range all.replacedInits.length).any fun k => (openInit? p all k).isSome then
      { all with init := some (closedInit sd.name all.replacedInits.length) } else sd
  let structs := p.structs.map moved
  if structs == p.structs then p else
    { p with structs := structs ++ [{ name := noValueMark, fields := [], copying := .none, fieldwiseInit := false, init := none
                                      deinit := none, methods := [] }] }

end MojoGrimoire.Comptime
