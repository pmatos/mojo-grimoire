import MojoGrimoire.Core.Vector
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.BorrowedArgs
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Print.Type
import MojoGrimoire.Parse.HashTypes

/-!
What takes a value into a hasher (#1770): `x.__hash__(hasher)` is a call of
the type's own `__hash__` for a struct, as is the library's hidden
`hasher.$update(x)`, and `hash(x)` gives the hash of `x` alone. A struct that declares
`Hashable` without a `__hash__` of its own gives its fields in order.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call that takes the value `r` into the hasher `h`. -/
def hashUpdate (prog : Program) (h : Expr) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let t ← materialized r.1 r.2
  if let some f := hashCall t then return (.call f [h, r.1], some .noneType)
  if let some (s, _) := declaredMethod prog (some t) "__hash__" then
    return (.call (methodCallee s "__hash__") [borrowedTransfer r.1, h], some .noneType)
  -- A struct has its own `__hash__` unless a field has no hash; the archetype
  -- of a type parameter, which never runs, stands for types that have one.
  let hashed := match t with
    | .struct s => isAppliedName s || isArchetype prog s
    | _ => true
  guard (hashed && hashable prog t)
  pure (.call (methodCallee (appliedName "Hasher" [Print.tyText t]) "$into") [h, borrowedTransfer r.1], some .noneType)

/-- What the place `p` holds, read: the value itself for one that a call
gives. -/
def placeValue : Place → Expr
  | .deref _ e => e
  | p => .place p

/-- The method call `p.m(args)` on the receiver `p` when it takes a value
into a hasher. -/
def hashingCall (prog : Program) (p : Expr × Option Ty) (m : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let hasher := some (Ty.struct hasherName)
  if m == "$update" && p.2 == hasher then
    let [r] := args.get | none
    hashUpdate prog p.1 r
  else if p.1 matches .str _ then none else do
    guard (m == "__hash__" && (declaredMethod prog p.2 m).isNone)
    let [h] := args.get | none
    guard (h.2 == hasher)
    hashUpdate prog h.1 p

/-- The call `hash(x)` of the prelude's function `f`. That of a vector is
outside the subset. -/
def hashConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "hash" && builtinName prog f)
  let [r] := args.get | none
  let t ← materialized r.1 r.2
  if t.lanes?.isSome then return (.call vectorOutside [borrowedTransfer r.1], some (.num (.int .uint64)))
  guard (hashable prog t)
  pure (.call (methodCallee ("Hasher[" ++ Print.tyText t ++ "]") "$of") [borrowedTransfer r.1],
    some (.num (.int .uint64)))

/-- Whether a value of the type `t` can be hashed as a field: a struct that
declares no `__hash__` when each of its fields can; `fuel` bounds how deep
the structs are looked into. -/
def hashedField (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t => match t with
    | .struct s => isAppliedName s || (hashable prog t &&
      (findStruct prog s).any fun sd => sd.methods.any (·.name == "__hash__") ||
        sd.fields.all (hashedField prog fuel ·.2))
    | t => hashable prog t

/-- The struct `sd` with the `__hash__` that it derives, when it declares
`Hashable` and has none. A field without a hash leaves it without one, which
only a use of it shows. -/
def withHash (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait || sd.archetype || isAppliedName sd.name || !conformsTo prog (.struct sd.name) "Hashable" ||
      sd.methods.any (·.name == "__hash__") ||
      !sd.fields.all (hashedField prog (prog.structs.length + 1) ·.2) then sd
  else
    let part (f : Name) := Stmt.expr (.method (.var "hasher") "$update" [.place (.field (.var "self") f)])
    { sd with methods := sd.methods ++ [⟨"__hash__", [⟨.read, "self", .struct sd.name⟩,
        ⟨.mutable, "hasher", .struct hasherName⟩], .noneType, sd.fields.map (part ·.1), none, false⟩] }

end MojoGrimoire.Parse
