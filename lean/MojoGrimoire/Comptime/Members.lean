import MojoGrimoire.Comptime.Bind
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Check.TraitDecls
import MojoGrimoire.Parse.TraitDefaults

/-!
What generic code knows of the `comptime` members that a trait asks for
(#2057).

A member of a trait has a type, as a parameter in brackets has: the traits that
bound an associated type, `comptime E: Copyable`, or the type of a value,
`comptime k: Int`. So the member `T.E` of a type parameter `T` is a type of its
own, of which only the bounds are known, and `T.k` is an unknown value. A member
with a value and no type has the type of that value: a literal and a type fix
it, so that generic code knows it
(`tests/sweep/associated-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type that the name `x` of the prelude names, if it names one. -/
def preludeType? (x : Name) : Option Ty :=
  if x == "NoneType" then some noneTy else
  if x == "Never" || x == neverName then some neverType else
  match namedType x, NumTy.ofPrelude? x with
  | .struct _, some t => some (.num t)
  | .struct _, none => if preludeTypes.contains x then some (.struct x) else none
  | t, _ => some t

/-- The type that the expression `e` names in a declaration whose members have
the values `member`, if they say it without a computation. -/
def writtenType (p : Program) (member : Name → Option Expr) : Nat → Expr → Option Ty
  | 0, _ => none
  | n + 1, .place (.var x) => preludeType? x <|>
    match p.constants.find? fun c => c.owner.isNone && c.name == x && c.sig.params.isEmpty with
    | some c => c.value.bind (writtenType p member n)
    | none => some (.struct x)
  | n + 1, .place (.field (.var "Self") x) => (member x).bind (writtenType p member n)
  | n + 1, .call "$type" [.list t []] =>
    some (Ty.substStructs ((Ty.structNames t).filterMap fun s => do
      let [_, x] := s.splitOn "Self." | none
      return (s, ← (member x).bind (writtenType p member n))) t)
  | _, _ => none

/-- The type `t` in the declaration `sd` with the value of each member of `Self`
that names a type. Of a trait or a type parameter, a member with a type of its
own is not known by its value. -/
def settledType (p : Program) (sd : StructDecl) (t : Ty) : Ty :=
  let open_ := sd.trait || sd.archetype
  let member (x : Name) : Option Expr :=
    let own (k : Name) := p.constants.find? fun c => c.owner == some k && c.name == x && c.sig.params.isEmpty && c.value.isSome &&
      !(open_ && !(c.bounds.isEmpty && c.ty == .unknown))
    ((own sd.name) <|> (conformedTraits p sd).findSome? (own ·.name)).bind (·.value)
  (writtenType p member 20 (.call "$type" [.list t []])).getD t

/-- The type `t`, written in the declaration `sd` or taken from a trait of it,
where `Self` is the name of `sd` and each member of `Self` is as `settledType`
says. -/
def typeIn (p : Program) (sd : StructDecl) (t : Ty) : Ty :=
  settledType p sd (Ty.renameStruct "Self" sd.name t)

/-- The traits that the expression `e` combines, if it is a combination of
traits, by name or through constants of the file. -/
def traitsIn (p : Program) : Nat → Expr → Option (List Name)
  | 0, _ => none
  | n + 1, .place (.var k) =>
    if preludeTraits.contains k || isFunctionTrait k || (isOpenFunction k && !isThinText k) || p.structs.any fun sd => sd.trait && sd.name == k then some [k] else do
      let c ← p.constants.find? fun c => c.owner.isNone && c.name == k && c.sig.params.isEmpty
      traitsIn p n (← c.value)
  | _ + 1, .call "$type" [.list (.struct k) []] => if isFunctionTrait k || isOpenFunction k && !isThinText k then some [k] else none
  | n + 1, .binary .bitAnd a b => return (← traitsIn p n a) ++ (← traitsIn p n b)
  | _, _ => none

/-- The traits that bound the member `c`, if it is a type: those after its `:`,
each by its own name. -/
def memberBounds (p : Program) (c : CtConst) : Option (List Name) :=
  let named (k : Name) := traitsIn p 100 (.place (.var k))
  match c.bounds, c.ty with
  | [], .struct k => named k
  | [], _ => none
  | ks, _ => (ks.mapM named).map List.flatten

/-- The trait `k` of the program `p` and those that it inherits: `Movable`, which every
struct has unless it opts out of it, only when a trait of the program names it. -/
def traitAndParents (p : Program) (k : Name) : List Name :=
  let ks := (boundNames p (p.structs.length + 1) [k]).eraseDups
  let named := ks.any fun k => (findStruct p k).any (·.conformances.contains "Movable")
  ks.filter fun x => x == k || x != "Movable" || named

/-- Whether the types of the signature of `fd` hold nothing of compile-time
code, no expression, nor `Self` inside another type, as in `List[Self]`. -/
def plainSignature (fd : FunDecl) : Bool :=
  let plain (t : Ty) := (Ty.structNames t).all fun s => s != "Self" && !isTypeExpression s && (nameParts s).isNone
  plain fd.result && fd.params.all (plain ·.ty) && (fd.raises matches .none || plain fd.raises.type)

/-- The signature in brackets of the declaration `key` of the program, its
plain type parameters included. -/
def signature? (p : Program) (key : Name) : Option CtSig :=
  p.signatures.lookup key <|>
    (p.generics.lookup key).map fun tps => { params := tps.map fun (t, bs) => { name := t, bounds := bs } }

/-- The key of the signature of the method of index `k` of the declaration
`sd`. -/
def methodKey (sd : StructDecl) (k : Nat) : Name :=
  let m := (sd.methods[k]?).elim "" (·.name)
  signatureKey (some sd.name) m ((sd.methods.take k).countP (·.name == m))

/-- Whether `c` is a part of a word in the text of a type or an expression. A name between backticks, of
whatever characters `Name.hidden` leaves there, is one word. -/
def isWordPart (c : Char) : Bool := Name.isContinue c || c == '`' || c.toNat ≥ 128

/-- The words of the text `s` of a type or an expression. -/
def nameWords (s : String) : List Name := s.splitToList (!isWordPart ·)

/-- Whether a type in the signature of `fd` names a constant of the file. -/
def namesConstant (p : Program) (fd : FunDecl) : Bool :=
  let names := (p.constants.filter (·.owner.isNone)).map (·.name)
  !names.isEmpty && (fd.result :: fd.params.map (·.ty)).any fun t => (Ty.structNames t).any fun s =>
    (nameWords s).any names.contains

/-- The methods of the trait `tr` whose signatures hold compile-time code: a
type such as `Self.E`, one that names a constant of the file, or parameters in brackets. Each comes with its index and
its signature in brackets. -/
def openMethods (p : Program) (tr : StructDecl) : List (FunDecl × Nat × CtSig) :=
  (tr.methods.zipIdx.map fun (fd, k) => (fd, k, (signature? p (methodKey tr k)).getD {})).filter
    fun (fd, _, sig) => !plainSignature fd || sig != {} || namesConstant p fd

/-- The parameters of `fd`, and its result under no name, with their types as
written, of which no value lacks a bound (`Scope.seen`). A `mut` parameter
takes a new value as one of the type that it has in the program. -/
def seenIn (fd : FunDecl) : List (Name × Ty × List Name) :=
  ("", fd.result, []) :: (fd.params.filter fun p => p.conv != .mutable || p.ty matches .list _).map fun p => (p.name, p.ty, [])

/-- The declaration `sd` of the program `p` with the methods `ms` that it takes
from traits after its own, and the program with their signatures. -/
def takingMethods (p : Program) (sd : StructDecl) (ms : List (StructDecl × FunDecl × CtSig)) :
    Program × StructDecl :=
  ms.foldl (init := (p, sd)) fun (p, sd) (tr, fd, sig) =>
    let key := signatureKey (some sd.name) fd.name (sd.methods.countP (·.name == fd.name))
    let statics := if givesStatic tr sd.name fd then [sd.nextName fd.name] else []
    ({ p with signatures := if sig == {} then p.signatures else p.signatures ++ [(key, sig)] },
     { sd with methods := sd.methods ++ [FunDecl.renameStruct tr.name sd.name fd], statics := sd.statics ++ statics })

end MojoGrimoire.Comptime
