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
numbers of the files that see it; those of the traits that it does not
give, since it stands in no file of the struct or of the trait, then, after a `#` each, the numbers of the files whose
traits it gives when it may not give every one; and its constants, with its operators that only a method of a struct can be. -/
def extendsDecorator : Name := "$extends"

/-- The name of what stands among the decorators of a function with imports in its body: the numbers of the
extensions that these let it see. -/
def seesDecorator : Name := "$sees"

/-- The number of the extension that the decorators `ds` of a method name. -/
def extensionIn (ds : List Decorator) : Option Nat :=
  ds.findSome? fun d => if d.name != extensionDecorator then none else
    match d.args with
    | some (.number n :: _) => some n.toNat
    | _ => none

/-- The decorators of the declaration at `key`, which may be the key of its signature (`signatureKey`): that has another
mark before the number of a second one of a name. -/
def Program.decoratorsAt (prog : Program) (key : Name) : List Decorator :=
  (prog.decorators.lookup (if key.contains '#' then key.replace "#" "$" else key)).getD []

/-- The number of the extension in which the method at `key` stands. -/
def Program.extensionOf (prog : Program) (key : Name) : Option Nat :=
  if prog.mark.isEmpty || prog.decorators.isEmpty then none else extensionIn (prog.decoratorsAt key)

/-- An extension of the program: its number, its head, the struct that it extends, the traits
that it gives and those that it lists in vain, the files that see it, each as `file:place` with its place among those
that the file sees, and the names of its constants. -/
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
`mark`. That of a constant of a type of the library is in the number of its extension, and that of an import's check
of a declaration (`importedCheck`) comes last. -/
def fileOfName (mark : String) (x : Name) : Nat :=
  if mark.isEmpty then 0 else
  let number (s : String) := (s.takeWhile Char.isDigit).toString.toNat?.getD 0
  match x.splitOn mark with
  | [_, f, e] => if f.startsWith "l" then number (e.drop 1).toString / 1000 else number (if f.startsWith "00" then e else f)
  | _ :: f :: _ => number f
  | _ => 0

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

/-- The place of the extension `e` among those that the body of the declaration `x` of the program sees, or `none` when it
does not see it. What the imports in the function let it see comes first, then the order is that of its file. -/
def Program.sightOf (prog : Program) (x : Name) (e : Extension) : Option Nat :=
  let own := (prog.decoratorsAt x).findSome? fun d => if d.name != seesDecorator then none else
    (d.args.getD []).findIdx? (· == .number e.number)
  own <|> do
    let file := s!"{((prog.extensionOf x).map (· / 1000)).getD (fileOfName prog.mark x)}:"
    let w ← e.seenIn.find? (·.startsWith file)
    (w.drop file.length).toString.toNat?.map (ownExtensions + ·)
where
  /-- More than the imports in a function let it see. -/
  ownExtensions : Nat := 1000000

/-- What tells that a body sees the extensions `es`, in this order. -/
def seesExtensions (es : List Nat) : Decorator := { name := seesDecorator, args := some (es.map fun (n : Nat) => .number n) }

/-- Whether the body of the declaration `x` of the program sees the extension `e`. -/
def Program.sees (prog : Program) (x : Name) (e : Extension) : Bool := (prog.sightOf x e).isSome

/-- The extension of each method of the struct `sd`, or `none` for one of its own. An initializer before the last one that
stands among the methods has the name of the next place (`StructDecl.variant`). -/
def Program.methodOrigins (prog : Program) (sd : StructDecl) : List (Option Nat) :=
  sd.methods.zipIdx.map fun (fd, k) =>
    if replacedInitName fd.name then prog.extensionOf (sd.name ++ "." ++ overloadName "__init__" (((overloadIndex fd.name).getD 0) - 1)) else
    let key := sd.name ++ "." ++ fd.name
    match (sd.methods.take k).countP (·.name == fd.name) with
    | 0 => prog.extensionOf key
    | n => prog.extensionOf (overloadName key n)

/-- The extension of each function of the program that is a member of a type of the library, or `none`. -/
def Program.functionOrigins (prog : Program) : List (Option Nat) :=
  prog.funs.zipIdx.map fun (fd, k) => prog.extensionOf (overloadName fd.name ((prog.funs.take k).countP (·.name == fd.name)))

/-- What marks, among the constants of the head of an extension, a name that uses of one have. -/
def usedConstant (x : Name) : Name := "@" ++ x

/-- The extension of the struct `s` that gives it the constant with the name `x` in the program. -/
def Program.constantExtension? (prog : Program) (s x : Name) : Option Extension :=
  (prog.extensionsOf s).find? fun e => e.constants.contains x || e.constants.contains (usedConstant x) ||
    x.endsWith s!"{prog.mark}x{e.number}"

/-- What starts a body that does not see some extensions: a call with their numbers (`Program.hiding`). -/
def unseenMark : Name := "$unseen"

/-- The block `ss` as that of a body that does not see the extensions `es`. -/
def withUnseen (es : List Nat) (ss : List Stmt) : List Stmt :=
  if es.isEmpty then ss else .expr (.call unseenMark (es.map fun (n : Nat) => .int n)) :: ss

/-- The extensions that the block `ss` does not see, and its statements (`withUnseen`). The mark comes after what was
put before the body, such as the array of a parameter `*xs`. -/
def unseenIn (ss : List Stmt) : List Nat × List Stmt :=
  let mark? : Stmt → Option (List Nat)
    | .expr (.call "$unseen" es) => some (es.filterMap fun | .int n => some n.toNat | _ => none)
    | _ => none
  match ss.findSome? mark? with
  | some es => (es, ss.filter (mark? · |>.isNone))
  | none => ([], ss)

/-- The name of a method that a body does not see. -/
def unseenName (mark : String) (m : Name) : Name := m ++ mark ++ "u"

/-- The program as a body finds it that does not see the extensions `es`. A struct has none of their methods: where it has no other
of a name, or only the first, each of theirs has a name that nothing uses. Any other, and each of their initializers, stays
in its place, and no call fits it. -/
def Program.hiding (prog : Program) (es : List Nat) : Program :=
  if es.isEmpty then prog else
  let hidden (o : Option Nat) : Bool := o.any es.contains
  -- As many parameters as before, but under names that have no default value.
  let taken (fd : FunDecl) : FunDecl :=
    let rest := (fd.params.drop 1).zipIdx.map fun (p, i) => { p with name := s!"{unseenMark}{i}", ty := .struct unseenMark }
    { fd with params := fd.params.take 1 ++ if rest.isEmpty then [⟨.read, unseenMark, .struct unseenMark⟩] else rest }
  let fits (origins : List (Option Nat)) (fds : List FunDecl) : List FunDecl := (fds.zip origins).map fun (fd, o) =>
    let seen := (fds.zip origins).filter fun (gd, p) => baseName gd.name == baseName fd.name && !hidden p
    if !hidden o then fd else if seen.all fun (gd, _) => (overloadIndex gd.name).isNone then { fd with name := unseenName prog.mark fd.name } else taken fd
  { prog with
    funs := if prog.funs.all fun fd => (prog.extensionOf fd.name).isNone then prog.funs else fits (prog.functionOrigins) prog.funs
    structs := prog.structs.map fun sd =>
      let origins := prog.methodOrigins sd
      let init (n : Nat) (fd : FunDecl) := if hidden (prog.extensionOf (overloadName (sd.name ++ ".__init__") n)) then taken fd else fd
      let inits := sd.replacedInits.foldl (init := ((#[] : Array FunDecl), 0)) fun (out, n) fd =>
        if fd.name == "__init__" then (out.push (init n fd), n + 1) else (out.push fd, n)
      { sd with
        replacedInits := inits.1.toList, init := sd.init.map (init inits.2)
        methods := fits origins sd.methods } }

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
