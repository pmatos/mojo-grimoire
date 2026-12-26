import MojoGrimoire.Check.HeldBounds
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Core.Vector
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.BorrowedArgs
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Print.Type
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.Writers

/-!
What takes a value into a hasher (#1770): `x.__hash__(hasher)` is a call of
the type's own `__hash__` for a struct, as is the library's hidden
`hasher.$update(x)`, and `hash(x)` gives the hash of `x` alone. A struct that declares
`Hashable` without a `__hash__` of its own that fits gives its fields in order.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- `Hashable`'s default for a struct, whose `self` has the type `self` (`ownType`),
named `m`, with the body `body`. -/
def hashDefault (self : Ty) (m : Name) (body : List Stmt) : FunDecl :=
  ⟨m, [⟨.read, "self", self⟩, ⟨.mutable, "hasher", .struct anyHasherName⟩], .noneType, body, none, false⟩

/-- The method `__hash__` of the struct `sd` that fits `Hashable`'s, which may be
one of several of its name. -/
def fittingHash? (prog : Program) (sd : StructDecl) : Option FunDecl :=
  sd.methods.find? fun fd => baseName fd.name == "__hash__" && !fd.raises && fd.result == .noneType &&
    fd.params.map (fun p => (p.conv, p.ty)) == (hashDefault (ownType prog sd.name) "" []).params.map fun p => (p.conv, p.ty)

/-- What hashes a value of the type `t`, a struct or the archetype of a type
parameter that has a `__hash__`. -/
def ownHash? (prog : Program) (t : Ty) : Option Name := do
  let .struct s := t | none
  let sd ← findStruct prog s
  let fd ← fittingHash? prog sd <|> findMethod sd "__hash__"
  pure (methodCallee sd.name fd.name)

/-- The call that takes the value `r` into the hasher `h`. -/
def hashUpdate (prog : Program) (h : Expr) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let t ← materialized r.1 r.2
  if let some f := hashCall t then return (.call f [h, r.1], some .noneType)
  -- A view of a text gives its bytes.
  if isTextSpan t then
    return (.call hashBytes [h, .call (viewedCallee (stringCallee "as_bytes") [0]) [borrowedTransfer r.1]], some .noneType)
  if let some f := ownHash? prog t then return (.call f [borrowedTransfer r.1, h], some .noneType)
  -- A struct has its own `__hash__`; the archetype of a type parameter, which
  -- never runs, stands for types that have one.
  let hashed := match t with
    | .struct s => isAppliedName (heldStruct s) || isArchetype prog s
    | _ => true
  guard (hashed && hashable prog t)
  pure (.call (methodCallee (appliedName "Hasher" [Print.tyText (hashedTy t)]) "$into") [h, borrowedTransfer r.1], some .noneType)

/-- What the place `p` holds, read: the value itself for one that a call
gives. -/
def placeValue : Place → Expr
  | .deref _ e => e
  | p => .place p

/-- Whether `t` is the type of a hasher: that of the library, that of any, or one
that conforms to `Hasher`. -/
def isHasher (prog : Program) (t : Option Ty) : Bool := t.any (conformsTo prog · "Hasher")

/-- The method call `p.m(args)` of the hasher `p` of a type that the program does not
declare, that of the library or that of any hasher (#2056). `retype` infers a list
literal for the type that takes it. -/
def hasherCall (p : Expr) (m : Name) (retype : Ty → Expr → Expr × Option Ty) (args : List (Expr × Option Ty)) :
    Option (Expr × Option Ty) := do
  match m, args with
  | "_update_with_simd", [(e, t)] =>
    match t with
    | some (.num k) => return (.call (hashNumber k) [p, e], some .noneType)
    | t => match t.bind (·.lanes?) with
      | some v => return (.call (hashLanes v) [p, borrowedTransfer e], some .noneType)
      | none => return (.call vectorOutside [p, borrowedTransfer e], some .noneType)
  | "update", args =>
    let bytes (r : Expr × Option Ty) : Expr := match r.1 with
      | .list .unknown _ => (retype byteSpan r.1).1
      | e => (given byteSpan (borrowedTransfer e, r.2)).1
    return (.call hashBytes (p :: args.map bytes), some .noneType)
  | "finish", [] => return (.call hashFinish [borrowedTransfer p], some (.num (.int .uint64)))
  | _, _ => none

/-- What the call `p.__hash__(args)` is that fits no `__hash__` of the type of `p`, when that is one of
the library's types with parts: too few or too many arguments, a hasher that is none or
cannot change, and last a part without a hash, which for a type parameter is
only unproven (#1215). -/
def unfitHash? (prog : Program) (p : Expr × Option Ty) (args : List (Expr × Option Ty)) : Option Expr := do
  let t ← materialized p.1 p.2
  guard (t matches .listIter _ (.view _) || (memberKind? prog t "__hash__").any (·.isMethod))
  match args with
  | [] => pure (.call (misboundCallee (.missing "hasher")) [])
  | [h] =>
    -- What the parts of a type are shows once it is declared.
    guard (declaredParts prog 4 t)
    if !isHasher prog h.2 || !(h.1 matches .place _) then
      pure (.call (hashCall .bool |>.getD "") [h.1, .bool true])
    else
      let lacking := (heldTypes prog 4 t).filter (!hashable prog ·)
      let unproven := !lacking.isEmpty && lacking.all fun u => match u with
        | .struct s => isArchetype prog s
        | _ => false
      pure (.call (unmetCallee unproven "__hash__") [])
  | _ => pure (.call (misboundCallee .extra) (args.map (·.1)))

/-- The method call `p.m(args)` on the receiver `p` when it takes a value
into a hasher, or gives the hash of one by a hasher that `p` makes. -/
def hashingCall (prog : Program) (p : Expr × Option Ty) (m : Name) (retype : Ty → Expr → Expr × Option Ty)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  if m == "hash" && p.2.any isHashBuilder then do
    let own ← p.2.bind hasherOf?
    let [r] := args.get | pure (.call "hash" (args.get.map (·.1)), some (.num (.int .uint64)))
    let t ← materialized r.1 r.2
    if !hashable prog t then pure (.call "hash" [r.1], some (.num (.int .uint64))) else
    pure (.call (methodCallee (ownHashName (hashedTy t) own) "$of") [borrowedTransfer r.1], some (.num (.int .uint64)))
  else if m == "$update" && isHasher prog p.2 then
    let [r] := args.get | none
    hashUpdate prog p.1 r <|> do
      -- A part of a derived hash, once its declared type shows that it has none.
      let t ← materialized r.1 r.2
      guard (declaredParts prog 4 t && !hashable prog t)
      pure (.call (lacking "Hashable") [], some .noneType)
  else if p.2 == some (.struct hasherName) && m != "finish" || p.2 == some (.struct anyHasherName) then
    hasherCall p.1 m retype args.get
  else if p.1 matches .str _ | .int _ | .num (.literal _) then none else do
    guard (m == "__hash__" && (declaredMethod prog p.2 m).isNone)
    let fits := match args.get with
      | [h] => if isHasher prog h.2 then hashUpdate prog h.1 p else none
      | _ => none
    fits <|> (unfitHash? prog p args.get).map (·, some .noneType)

/-- The names of the prelude's `hash` in a call of it, which may give the type of
the hashers of the library as its parameter (#2056). -/
def hashNames : List Name := ["hash", s!"hash[{defaultHasher}]", s!"hash[HasherType={defaultHasher}]"]

/-- The call `hash(x)` of the prelude's function `f`, or a new hasher
`DefaultHasher()`. -/
def hashConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  if f == defaultHasher && prog.imported.contains f && args.get.isEmpty then
    return (.call hasherName [], some (.struct hasherName))
  guard (hashNames.contains f && builtinName prog "hash" && (f == "hash" || prog.imported.contains defaultHasher))
  let [r] := args.get | none
  let t ← materialized r.1 r.2
  let (r, t) := if isTextSpan t then ((.call "String" [r.1], some .string), .string) else (r, t)
  guard (hashable prog t)
  pure (.call (methodCallee ("Hasher[" ++ Print.tyText (hashedTy t) ++ "]") "$of") [borrowedTransfer r.1],
    some (.num (.int .uint64)))

/-- Whether a value of the type `t` can be hashed as a field. An applied type
of the library shows that only once it is declared. -/
def hashedField (prog : Program) (t : Ty) : Bool :=
  hashable prog t || (match t with
    | .struct s => isAppliedName s
    | _ => false)

/-- The struct `sd` with the `__hash__` that it derives, when it declares
`Hashable` and has none that fits (`withDefault`). In place of a field without a hash stands what shows
that (`lacking`), once the method is used. -/
def withHash (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait || sd.archetype || isAppliedName sd.name || !conformsTo prog (.struct sd.name) "Hashable" then sd
  else
    let part (f : Name) (t : Ty) := Stmt.expr (if hashedField prog t
      then .method (.var "hasher") "$update" [.place (.field (.var "self") f)] else .call (lacking "Hashable") [])
    (withDefault sd "__hash__" (fittingHash? prog sd) (hashDefault (ownType prog sd.name) · (sd.fields.map fun (f, t) => part f t))).2

end MojoGrimoire.Parse
