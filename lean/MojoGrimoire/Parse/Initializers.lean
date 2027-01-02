import MojoGrimoire.Core.Conventions
import MojoGrimoire.Check.Overloads
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.LengthValues
import MojoGrimoire.Parse.OpenConversions
import MojoGrimoire.Parse.StaticTupleTypes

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

/-- The name of the copy for `n` arguments of the initializer of `sd` that takes
any number of them and has the number `k` (`packCopy`, #1917), where `base` is
`__init__` or the struct's name: an overload name after those of the struct's
own initializers and the synthesized one. -/
def initCopy (sd : StructDecl) (base : Name) (k n : Nat) : Name :=
  overloadName base ((sd.earlierInits.length + 1) * (n + 1) + 1 + k)

/-- A number for the names `keys` of the arguments that a call gives an initializer's
`**k`, of its own and larger than any number of arguments, so that the copy for them
can have a name as those for `*xs` have (`initCopy`). -/
def keysNumber (keys : List Name) : Nat :=
  ("*" ++ ",".intercalate keys).foldl (fun n c => n * 1114112 + c.toNat) 1

/-- The initializers that a construction of the struct `sd` chooses among,
like a free call (#1405), in the order written and then the one that
`@fieldwise_init` synthesizes: each gives the struct. The last written one
keeps the bare name, and any other takes an overload name
(`StructDecl.variant`). The synthesized one ranks fields passed by value as
`imm`, the rest as `var`. Each says whether it is declared `@implicit`. Only
the cases of an `enum` or a `union` call the one that takes its hidden fields
(#1810). -/
def initCandidates (prog : Program) (sd : StructDecl) : List Candidate :=
  let written (name : Name) (fd : FunDecl) : Candidate :=
    -- As `MojoGrimoire.Check.callSig` gives it: a type with origins names those of the arguments.
    let own := fd.params.head?.elim (.struct sd.name) (·.ty)
    { name, fd := { fd with params := fd.params.tail, result := if holdsPointer own then own else .struct sd.name } }
  let earlier := sd.earlierInits
  let last := if sd.init.isSome then earlier.length + 1 else 0
  let name := overloadName sd.name last
  let ps := sd.fields.map fun (x, t) => Param.mk (if byValueIn prog t then .read else .owned) x t
  let all := earlier.mapIdx (fun i fd => written (overloadName sd.name (i + 1)) fd) ++
    sd.init.toList.map (written sd.name) ++
    if synthesizesFieldwise sd && !sd.fields.any (·.1 == tagField) then
      [{ name, fd := ⟨name, ps, ownType prog sd.name, [], none, false⟩ }] else []
  if sd.implicitInits.isEmpty then all else
    all.zipIdx.map fun (c, i) => { c with implicit := sd.implicitInits.contains i }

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

/-- Whether the expression `e` is a constant: an `Int` or a `Bool`
literal, `None`, or an operator but `and` and `or` on constants, which a `read`
parameter takes as it is (`MojoGrimoire.Check.ResArg`). -/
def constantArg : Expr → Bool
  | .int _ | .num _ | .bool _ => true
  | .call f [] => f == noneCall
  | .unary _ a => constantArg a
  | .binary op a b => op != .and && op != .or && constantArg a && constantArg b
  | _ => false

/-- What a conversion knows of the value `e` of the type `u`. -/
def convertedArg (e : Expr) (u : Ty) : ResArg :=
  { ty := some u, constant := constantArg e, number := numLiteral e, copied := constantArg e && copiedConstant e
    form := match e with
      | .transfer _ | .place (.transferred _) => .transfer
      | .place _ | .copy _ => .place true
      | _ => .value }

/-- An initializer that converts a value: the name that a construction calls it by, its
candidate, the parameter that takes the value, the others, and what the conversion gives those
that take any number of arguments (#1917). -/
structure Conversion where
  name : Name
  cand : Candidate
  first : Param
  others : List Param
  given : Given := {}

/-- The initializer `c` of the struct `sd` with the number `i` as a conversion. A `*xs` takes the
value if it is the first parameter, and nothing otherwise; a `**k` takes nothing. -/
def conversionBy? (prog : Program) (sd : StructDecl) (c : Candidate) (i : Nat) : Option Conversion := do
  let ps := c.fd.params
  let first ← ps.head?
  let copy := initCopy sd sd.name ((overloadIndex c.name).getD 0)
  let keyed := ((prog.markers.lookup (overloadName (sd.name ++ ".__init__") i)).bind (·.keywords)).isSome
  if keyed then
    guard (ps.length > 1)
    let others := ps.tail.dropLast.filter (!isPack ·.name)
    return { name := copy (keysNumber []), cand := c, first, others, given := { keywords := some 0 } }
  if !ps.any (isPack ·.name) then return { name := c.name, cand := c, first, others := ps.tail }
  let n := if isPack first.name then 1 else 0
  pure { name := copy n, cand := c, first, others := ps.tail.filter (!isPack ·.name), given := { xs := some n } }

/-- The one of the initializers `cs` that converts the value `e` of the type `u`: the one that a
construction of it would run; none when two fit equally well (#1917). -/
def bestConversion? (prog : Program) (e : Expr) (u : Ty) (cs : List Conversion) : Option Conversion :=
  match cs with
  | [c] => some c
  | cs => match pickBound prog (cs.map fun c => (c.cand, c.given, 0,
        (c.first, { convertedArg e u with inMemory := isPack c.first.name }) :: c.others.map fun p => (p, defaultArg p))) with
    | .one best => cs.find? (·.cand.name == best.name)
    | _ => none

/-- The initializers of the struct `sd` declared `@implicit` that take a value of the type `u`. -/
def conversionsOf (prog : Program) (sd : StructDecl) (u : Ty) : List Conversion :=
  let u := if u matches .str _ then .string else u
  ((initCandidates prog sd).zipIdx.filterMap fun (c, i) =>
    if c.implicit then conversionBy? prog sd c i else none).filter fun c =>
    -- One with parameters in brackets takes a function by the type that its bound names.
    c.first.ty == u || c.others.any (·.name.startsWith "$o") && nameConverts u c.first.ty

/-- Whether the expression `e` names a place, and so no function. -/
def namesHolder : Expr → Bool
  | .place _ | .transfer _ | .copy _ => true
  | _ => false

/-- The initializer of the struct `sd` that is declared for the literal `e` (`madeEntry`). -/
def literalInit? (prog : Program) (sd : StructDecl) (e : Expr) : Option (Name × Param × List Expr) := do
  let asked ← literalAsked? e
  let made := ((← prog.defaults.lookup (openInitsKey sd.name)).filter fun (x, t) => x.startsWith "$" && t == .list asked []).map (·.1)
  let c ← (initCandidates prog sd).find? (·.fd.params.any (made.contains ·.name))
  let first ← c.fd.params.head?
  let i ← (initCandidates prog sd).findIdx? (·.name == c.name)
  let (tags, ps) := c.fd.params.tail.partition (made.contains ·.name)
  pure (c.name, first, defaultValues prog (overloadName (sd.name ++ ".__init__") i) ps ++ tags.map fun _ => .int 0)

/-- The initializer that converts the value `e` of the type `u` to the type `t`,
by the name that a construction calls it by, with the parameter that takes
the value and the default values of the others (`bestConversion?`). The one that an initializer
with parameters in brackets gives may not be there yet (`openConversion?`). -/
def implicitInit? (prog : Program) (u t : Ty) (e : Expr := .funRef "") : Option (Name × Param × List Expr) := do
  let .struct s := t | none
  let sd ← findStruct prog s
  guard (!sd.implicitInits.isEmpty)
  -- An initializer with parameters in brackets takes a function by its name alone.
  let held := u matches .fn .. && namesHolder e
  let there := (conversionsOf prog sd u).filter fun c => !held || !c.others.any (·.name.startsWith "$o")
  let ordinary := if u matches .str _ then .string else u
  -- A literal has the type of its literals before any other.
  if let some r := literalInit? prog sd e <|> literalConversion? prog sd ordinary e then return r
  if there.isEmpty then if held then none else openConversion? prog sd ordinary else
  let c ← bestConversion? prog e u there
  -- What tells one such initializer from the others comes last.
  let (tags, ps) := c.others.partition (·.name.startsWith "$o")
  let i ← (initCandidates prog sd).findIdx? (·.name == c.cand.name)
  pure (c.name, c.first, defaultValues prog (overloadName (s ++ ".__init__") i) ps ++ tags.map fun _ => .int 0)

/-- The argument of a call of `f`, inferred, where `f` makes an `Error` of it or
raises one: a struct, or a list of them, is written as `String` writes it
(#1918). -/
def textArg (prog : Program) (f : Name) (r : Expr × Option Ty) : Expr :=
  let written := (r.2.map elemBase).any fun t => t matches .struct _ && t != errorTy prog && printable prog t
  if (f == "Error" || f == raiseCallee) && written && builtinName prog "String" then
    .call "String" [borrowedTransfer r.1]
  else r.1

/-- The construction that stands for the conversion of the value `e` of the type `u` to the type `t`,
where two initializers convert it equally well: it is ambiguous (#1917). -/
def ambiguousConversion? (prog : Program) (u t : Ty) (e : Expr) : Option (Expr × Option Ty) := do
  let .struct s := t | none
  let sd ← findStruct prog s
  guard ((conversionsOf prog sd u).length > 1 ||
    ((prog.defaults.lookup (openInitsKey sd.name)).getD []).contains (tiedEntry (if u matches .str _ then .string else u)))
  pure (.call (ambiguousName (methodCallee s "__init__")) [borrowedTransfer e], some t)

/-- Why the function `e` does not convert by the initializer whose parameter is called `x`, though it is
the one chosen: only the name of a function converts there and a place holds `e`, or no function does
(`brokenFunction`). -/
def unconverted? (x : Name) (e : Expr) : Option Misbinding :=
  match [true, false].find? (brokenFunction · == x) with
  | some changes => some (if namesHolder e then .held else .broken changes)
  | none => if x == namedFunction && namesHolder e then some .held else none

/-- The inferred value `r` converted to the type `t` by an initializer of
that type (`implicitInit?`), if one converts it. The initializer borrows a
transfer that its parameter does not take. Anything that can be written converts
to an `Error` with its text (#1918). A variant that has no type for the
value fails when it is instantiated (`otherType`), but the name of a type
converts to none; `None` is no value of `NoneType` there. A literal that names a
convention converts to that `CallingConvention` (#1907). Some conversions of functions
fail once they are chosen (`unconverted?`). -/
def converted? (prog : Program) (t : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  if t == errorTy prog then
    guard (r.2 != some t && r.2.any (printable prog) && builtinName prog "Error")
    return (.call "Error" [textArg prog "Error" (borrowedTransfer r.1, r.2)], some t)
  let u ← r.2
  guard !(isTypeValueTy u)
  if let (.str text, .struct s) := (u, t) then
    if s == conventionName && prog.imported.contains s then return (← conventionValue? text, some t)
  if let some r := lengthAs? prog t r then return r
  if let some ts := variantTypes? prog t then
    let none := r.1 matches .call "$none" []
    if u != t && !(r.1 matches .list .unknown _) && (none || !ts.contains (textual u)) then return (otherType t, some t)
  if let some n := indexCount? t then return ← indexListFrom t n u r.1
  if let (.list .unknown _, .array v n, .struct s) := (r.1, u, t) then
    let sd ← findStruct prog s
    guard !sd.implicitInits.isEmpty
    let plain := (initCandidates prog sd).zipIdx.filterMap fun (c, i) =>
      if sd.implicitInits.contains i then c.fd.params.head?.map (·.ty) else none
    let fits := literalInits prog sd plain v n
    guard (fits > 0)
    -- That two fit is what the call of a function asks.
    return (.call (noMatchName (methodCallee s "__init__")) (borrowedTransfer r.1 :: if fits > 1 then [.int fits] else []), some t)
  let some (name, prm, rest) := implicitInit? prog u t r.1 | ambiguousConversion? prog u t r.1
  if let some why := unconverted? prm.name r.1 then return (.call (misboundCallee why) [borrowedTransfer r.1], some t)
  let e := (given prm.ty r).1
  let e := if prm.conv == .owned then e else borrowedTransfer e
  pure (.call name (e :: rest), some t)

end MojoGrimoire.Parse
