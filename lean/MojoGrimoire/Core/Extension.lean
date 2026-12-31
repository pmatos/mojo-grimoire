import MojoGrimoire.Core.Program

/-!
The extensions of a program (#2503).

`__extension P(T):` adds members to the struct `P`. It is a declaration of its own: which bodies
see it, which of its members clash and what a trait asks of it follow from which extension a member
stands in. The program keeps the members among those of the struct, each with the number of its
extension. One function for each
extension, its head, has the extension's turn among the declarations, and tells what it gives. These facts stand among the
decorators, under names that no program can write.
-/

namespace MojoGrimoire.Core

/-- The name of what stands among the decorators of a method for the extension that it is in,
whose number is its argument. -/
def extensionDecorator : Name := "$extension"

/-- The name of what stands among the decorators of the head of an extension: its number, then four
texts, with spaces between the names in each: the struct that it extends and the traits that it lists; the
numbers of the files and the names of the functions that see it; those of the traits that it does not
give, since it stands in no file of the struct or of the trait, then, after a `#` each, the numbers of the files whose
traits it gives when it may not give every one; and its constants, with its operators that only a method of a struct can be. -/
def extendsDecorator : Name := "$extends"

/-- The number of the extension that the decorators `ds` of a method name. -/
def extensionIn (ds : List Decorator) : Option Nat :=
  ds.findSome? fun d => if d.name != extensionDecorator then none else
    match d.args with
    | some (.number n :: _) => some n.toNat
    | _ => none

/-- The number of the extension in which the method at `key` stands. -/
def Program.extensionOf (prog : Program) (key : Name) : Option Nat :=
  if prog.mark.isEmpty || prog.decorators.isEmpty then none else (prog.decorators.lookup key).bind extensionIn

/-- An extension of the program: its number, its head, the struct that it extends, the traits
that it gives and those that it lists in vain, where it is seen, and the names of its constants. -/
structure Extension where
  number : Nat
  head : Name
  target : Name
  traits : List Name
  orphans : List Name := []
  seenIn : List String := []
  constants : List Name := []
  deriving Repr

/-- The number of the file whose declaration has the name `x` in a program that is joined with
`mark`. -/
def fileOfName (mark : String) (x : Name) : Nat :=
  if mark.isEmpty then 0 else
  ((((x.splitOn mark)[1]?).getD "").takeWhile Char.isDigit).toString.toNat?.getD 0

/-- Those of the traits `ks`, and of all that they inherit, `fuel` levels deep, that an extension does not give, where
it gives those of the files `near` alone. -/
def Program.orphansOf (prog : Program) (near : List String) : Nat → List Name → List Name
  | 0, _ => []
  | n + 1, ks => ks.flatMap fun k =>
    let parents := ((prog.structs.find? fun sd => sd.trait && sd.name == k).map (·.conformances)).getD []
    (if (k.splitOn prog.mark).length > 1 && near.contains (toString (fileOfName prog.mark k)) then [] else [k]) ++
      prog.orphansOf near n parents

/-- The extensions of the program, in the order of their turns. -/
def Program.extensions (prog : Program) : List Extension :=
  if prog.mark.isEmpty then [] else prog.decorators.filterMap fun (key, ds) => ds.findSome? fun d =>
    if d.name != extendsDecorator then none else
    match d.args with
    | some [.number n, .text s, .text seen, .text orphans, .text constants] => match s.splitOn " " with
      | target :: traits =>
        let words (s : String) := (s.splitOn " ").filter (!·.isEmpty)
        let (near, orphans) := (words orphans).partition (·.startsWith "#")
        let orphans := if near.isEmpty then orphans else
          (prog.orphansOf (near.map fun f => (f.drop 1).toString) (prog.structs.length + 1) (traits.filter (!·.isEmpty))).eraseDups
        some { number := n.toNat, head := key, target, traits := traits.filter fun t => !t.isEmpty && !orphans.contains t
               orphans, seenIn := words seen, constants := words constants }
      | [] => none
    | _ => none

/-- The extensions of the struct `s`. -/
def Program.extensionsOf (prog : Program) (s : Name) : List Extension :=
  if prog.decorators.isEmpty then [] else prog.extensions.filter (·.target == s)

/-- The traits of the prelude that a function of the library asks for of a value that it is given, and
of nothing that the value holds. -/
def operationTraits : List Name :=
  ["Sized", "SizedRaising", "Absable", "Intable", "IntableRaising", "Floatable", "FloatableRaising", "Boolable",
   "Indexer", "Roundable", "Powable", "Ceilable", "Floorable", "Truncable", "CeilDivable", "CeilDivableRaising",
   "DivModable", "Writable", "Hashable", "Equatable", "Comparable", "Stringable", "Representable", "PathLike"]

/-- The program with each struct as one that conforms to those of `operationTraits` that its extensions
give it, and whose values are copied implicitly when it is `Copyable` and an extension says so. What holds
such a value does not see the first (`Program.isGiven`). -/
def Program.withGiven (prog : Program) : Program :=
  if prog.extensions.all (·.traits.isEmpty) then prog else
  { prog with structs := prog.structs.map fun sd =>
      let traits := (prog.extensionsOf sd.name).flatMap (·.traits)
      let given := traits.filter fun k => operationTraits.contains k && !sd.conformances.contains k
      let copying := if sd.copying == .explicit && traits.contains "ImplicitlyCopyable" then .implicit else sd.copying
      { sd with copying, conformances := sd.conformances ++ given.eraseDups } }

/-- Whether only an extension gives the struct `s` the trait `k`. -/
def Program.isGiven (prog : Program) (s k : Name) : Bool :=
  (prog.extensionsOf s).any (·.traits.contains k)

/-- Whether only an extension gives the values of the type `t` the trait `k`, so that a list or another value that
holds one does not have it. -/
def Program.holdsGiven (prog : Program) (t : Ty) (k : Name) : Bool := match t with
  | .struct s => prog.isGiven s k
  | _ => false

/-- Whether the method at `key` may be the one that a trait of its struct asks for: it is one of the
struct itself, or its extension gives a trait. -/
def Program.isWitness (prog : Program) (key : Name) : Bool :=
  match prog.extensionOf key with
  | some n => prog.extensions.any fun e => e.number == n && !e.traits.isEmpty
  | none => true

/-- Whether the body of the declaration `x` of the program sees the extension `e`. -/
def Program.sees (prog : Program) (x : Name) (e : Extension) : Bool :=
  let file := ((prog.extensionOf x).map (· / 1000)).getD (fileOfName prog.mark x)
  e.seenIn.contains (toString file) || e.seenIn.contains x

/-- The extension of each method of the struct `sd`, or `none` for one of its own. -/
def Program.methodOrigins (prog : Program) (sd : StructDecl) : List (Option Nat) :=
  sd.methods.zipIdx.map fun (fd, k) =>
    let key := sd.name ++ "." ++ fd.name
    match (sd.methods.take k).countP (·.name == fd.name) with
    | 0 => prog.extensionOf key
    | n => prog.extensionOf (overloadName key n)

/-- The methods of the struct `sd` but for those that extensions give it. -/
def Program.ownMethods (prog : Program) (sd : StructDecl) : List FunDecl :=
  if prog.mark.isEmpty || prog.decorators.isEmpty then sd.methods else
  ((sd.methods.zip (prog.methodOrigins sd)).filter (·.2.isNone)).map (·.1)

/-- The struct `sd` without the initializers that extensions give it. -/
def Program.withOwnInits (prog : Program) (sd : StructDecl) : StructDecl :=
  if prog.mark.isEmpty || prog.decorators.isEmpty then sd else
  let own (n : Nat) := (prog.extensionOf (overloadName (sd.name ++ ".__init__") n)).isNone
  let count := (sd.replacedInits.filter (·.name == "__init__")).length
  let earlier := (sd.replacedInits.foldl (init := ((#[] : Array FunDecl), 0)) fun (out, n) fd =>
    if fd.name != "__init__" then (out.push fd, n) else (if own n then out.push fd else out, n + 1)).1
  { sd with replacedInits := earlier.toList, init := sd.init.filter fun _ => own count }

end MojoGrimoire.Core
