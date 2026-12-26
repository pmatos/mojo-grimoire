import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.IteratorSource
import MojoGrimoire.Parse.TextIterSource
import MojoGrimoire.Parse.TruthTests
import MojoGrimoire.Parse.PointerOrigins

/-!
The types of the iterators that a variable holds (#1825).

`var it = enumerate(xs)` is a value of a struct of the library, which holds the
iterator that it asks for its elements, `_Enumerate[I]`. What walks a list, an
array or a view holds a pointer to it, or the view, and so names its origin
(`MojoGrimoire.Check.holdingTy`): the iterator of another list has another type.
What owns its elements holds them in a list. A range is an iterator itself.

Each such struct has `__next__`. That of an iterator over a list gives a
reference to the element, so it has `$take` too, which gives a copy.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the iterators of the kind `g` that hold values of the types
`ts`, or of the ranges of the kind `g`. The name of an iterator writes the type
of a range as `_StridedRange[Int]`. -/
def iteratorOf (g : Name) (ts : List Ty) : Ty :=
  let range := do
    let [u] := ts | none
    [RangeForm.zero, .sequential, .strided].map (RangeType.mk · u) |>.find? fun (r : RangeType) => r.baseName == g
  range.elim (holdingTy (appliedName g) (ts.map fun t => (rangeType? t).elim t fun r =>
    .struct (appliedName r.baseName [Print.tyText r.elem]))) (·.ty)

/-- Whether the type `t` is that of an iterator that a variable holds. -/
def isIteratorTy (t : Ty) : Bool := walksValues t

/-- Whether iterators of the type `t` own the elements that they still give. -/
def ownsElements : Ty → Bool
  | .struct s => (s.splitOn "_Owned").length > 1
  | _ => false

/-- The kinds of iterators that give references to the elements of a collection:
from the first one on, and from the last one. -/
def referenceIterators : List (Name × Name) :=
  [("_ListIter", "_ReversedIter"), ("_KeyIter", "_ReversedKeyIter"), ("_ValueIter", "_ReversedValueIter"),
   ("_EntryIter", "_ReversedEntryIter")]

/-- Whether iterators of the type `t` give references to the elements. -/
def givesReferences (t : Ty) : Bool :=
  isIteratorTy t && referenceIterators.any fun (g, h) => [g, h].contains ((genericOf? (typeName t)).getD "")

/-- What a list of its own holds for the collections of the type `t`, if the
program declares them: the elements of a set, a deque or a linked list, and the
pairs of a dictionary or a counter. -/
def collectionEntry? (prog : Program) (t : Ty) : Option Ty := do
  let .struct s := t | none
  guard (isAppliedName s)
  let .list u ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  pure u

/-- The type of what the iterators of the kind `g` give of a collection of the
type `t`, and the field of an entry that holds it. -/
def collectionPart? (prog : Program) (g : Name) (t : Ty) : Option (Ty × String) := do
  let entry ← collectionEntry? prog t
  if isDictTy t || isCounterTy t then
    let sd ← findStruct prog (typeName entry)
    if g == "_EntryIter" then return (entry, "")
    let part := if g == "_KeyIter" then "key" else "value"
    pure (← sd.fields.lookup part, "." ++ part)
  else
    guard (g == "_KeyIter")
    pure (entry, "")

/-- The struct of the program that the type `t` is, when an iterator function
takes its values: `__iter__` gives a value of a type that names no origin. -/
def programIterable? (prog : Program) (t : Ty) : Option FunDecl := do
  let .struct s := t | none
  guard (!isAppliedName s && s.all fun c => c.isAlphanum || c == '_')
  let sd ← findStruct prog s
  guard (sd.conformances.contains "Iterable")
  let [fd] := sd.methods.filter (baseName ·.name == "__iter__") | none
  guard (fd.origin.isNone && fd.params.length == 1)
  pure fd

/-- The type of the elements that the iterator of the type `t` gives, if the
program declares it. -/
def iteratorElem? (prog : Program) (t : Ty) : Option Ty :=
  match rangeType? t, t with
  | some r, _ => some r.elem
  | none, .struct s => do
    let fd ← (findStruct prog s).bind (findMethod · "__next__")
    pure (openedTy s fd.result)
  | none, _ => none

/-- The type of the elements of what no iterator function makes and no list holds:
a collection, an optional value or a value of the program. -/
def collectionElem? (prog : Program) (t : Ty) : Option Ty :=
  (collectionPart? prog "_KeyIter" t).map (·.1) <|>
  (if isOptionalTy t then do
    let .list u ← (findStruct prog (typeName t)).bind (·.fields.lookup heldField) | none
    pure u else none) <|>
  (programIterable? prog t).bind fun fd => do
    let next ← (findStruct prog (typeName fd.result)).bind (findMethod · "__next__")
    guard next.origin.isNone
    pure next.result

/-- The type of the iterator that `reversed` makes of the one `e` of the type `t`,
which `values` or `items` has just given. -/
def reversedWalk? (e : Expr) (t : Ty) : Option Ty := do
  let .struct s := t | none
  let g ← genericOf? (typeName t)
  guard ((g == "_ValueIter" || g == "_EntryIter") && e matches .list (.struct _) [.call ..])
  pure (.struct ("_Reversed" ++ s.drop 1))

/-- The iterator that a pointer of the type `t` points to: `zip` holds one to each
iterator that it copies, and to each `Optional` that it makes an iterator of. -/
def borrowedIterator? : Ty → Option Ty
  | .listIter t (.pointer ..) => if isIteratorTy t then some t else if isOptionalTy t then some (iteratorOf "_OptionalIter" [t]) else none
  | _ => none

/-- Whether an iterator of the type `t` that walks an `Optional` owns it, if it does walk one: an
iterator function makes such an iterator itself. -/
def optionalWalk? (t : Ty) : Option Bool := do
  let .struct s := t | none
  [("_OptionalIter", false), ("_OwnedOptionalIter", true)].lookup (← genericOf? (heldStruct s))

/-- What an iterator of the kind `g` that holds a value of the type `t` walks:
the type of the elements, how many there are, one of them, and the one at the
position that a text says. -/
def walkedParts? (prog : Program) (g : Name) : Ty → Option (Ty × String × String × (String → String))
  | .listIter (.list u) (.pointer ..) => some (u, "len(items[])", "self.items[][0]", fun i => s!"self.items[][{i}]")
  | .listIter (.array u n) (.pointer ..) => some (u, toString n, "self.items[][0]", fun i => s!"self.items[][{i}]")
  | .listIter t (.pointer ..) => do
    let (u, part) ← collectionPart? prog g t
    let entries := "self.items[]._entries"
    let at' (i : String) := if isSequenceTy t then i else s!"_tableAt(self.items[]._table, {i})"
    pure (u, "len(items[]._entries)", s!"{entries}[0]{part}", fun i => s!"{entries}[{at' i}]{part}")
  | .listIter u _ => some (u, "len(items)", "self.items[0]", fun i => s!"self.items[{i}]")
  | _ => none

/-- How the iterator `place` of the type `t` is asked for a value of its next
element. -/
def takeText (t : Ty) (place : String) : String :=
  if givesReferences t then s!"{place}._take()" else s!"{place}.__next__()"

/-- How many elements `place` still gives, an iterator of the type `t`: at least,
and at most, or a negative number when it does not know. -/
def boundTexts (t : Ty) (place : String) : String × String :=
  if isIteratorTy t then (s!"{place}._least()", s!"{place}._most()")
  else if (rangeType? t).isSome then (s!"{place}.__len__()", s!"{place}.__len__()")
  else ("0", "-1")

/-- The number of elements that a call of `min` gives for the bounds `xs`, of
which some may be unknown, as `MojoGrimoire.Parse.boundTexts` writes them. -/
def leastText : List String → String
  | [] => "0"
  | [x] => x
  | x :: xs => s!"min({x}, {leastText xs})"

/-- The traits of an iterator whose values are copied as `copying` says. One that no copy is made of
is iterable only when a loop owns it, and one that copies by its name alone only when it does not. -/
def iteratorTraits (copying : Copying) : List Name :=
  ["Movable", "Deinitable", "Iterator"] ++ match copying with
    | .none => ["IterableOwned"]
    | .implicit => ["Iterable", "Copyable", "ImplicitlyCopyable"]
    | _ => ["Iterable", "IterableOwned", "Copyable"]

/-- The struct of the iterators named `s`, the kind of iterator that `ts`
applies. -/
def iteratorDecl (prog : Program) (s : Name) (ts : List Ty) : Option StructDecl := do
  let g ← genericOf? s
  let self := holderTy s
  -- A `zip` holds pointers to the iterators that it copies.
  let args := ts
  let ts := if g == "_ZipIterator" then args.map fun t => (borrowedIterator? t).getD t else args
  let elems := ts.map (iteratorElem? prog)
  let stops := stopTy prog != errorTy prog
  let stop := if stops then "raise StopIteration()" else "raise Error(\"StopIteration\")"
  let copies := ts.map (copyingOf prog)
  let bounds := tupleOf [.int, optionalOf .int]
  let read (elem : Ty) (more : List (Name × Ty)) (texts : List (String × String)) (parts : List String) : Option StructDecl := do
    let types := [("Walk", self), ("K", elem), ("Bounds", bounds), ("Bound", optionalOf .int), ("Maybe", optionalOf elem)] ++ more
    let marks := types.map fun (x, _) => (x, Ty.struct ("$$" ++ x))
    let marks := ("Self", .struct "$$Walk") :: marks
    let drawn := (((texts.lookup "TAKEN").getD "").splitOn "self").intersperse "walk" |> String.join
    let texts := texts ++ [("DRAWN", drawn), ("raises Stop", if stops then "raises StopIteration" else "raises"), ("STOP", stop)]
    let sd ← joined (← parts.mapM (fromSource marks texts))
    let σ : List (Name × Ty) := types.map fun (x, t) => ("$$" ++ x, t)
    -- A type that stands before arguments is the name of a call.
    let made : Expr → Expr
      | .call f es => match σ.lookup f, es with
        | some (.num n), [e] => .unary (.cast n) e
        | some t, _ => if isIteratorTy t then construction t es else .list t es
        | none, _ => .call f es
      | e => e
    let mapped := FunDecl.mapIn (Ty.substStructs σ) made
    let sd := { sd with
      name := s, fields := sd.fields.map fun (f, t) => (f, Ty.substStructs σ t)
      init := sd.init.map mapped, replacedInits := []
      methods := sd.methods.map mapped ++ sd.earlierInits.mapIdx fun i fd => { mapped fd with name := overloadName fd.name (i + 1) } }
    let all := { prog with structs := prog.structs ++ [sd], markers := if (slotsOf s).isEmpty then prog.markers else
      prog.markers ++ [(s, { refs := (slotsOf s).map fun o => (o, [⟨openRoot o, []⟩]) })] }
    pure { sd with init := sd.init.map (FunDecl.origins all), methods := sd.methods.map (FunDecl.origins all) }
  let walking (copying : Copying) := if copying == .none then [movedIterSource] else [copiedIterSource, listedIterSource]
  let tested (elem : Ty) := if isBoolable prog elem then [testedIterSource] else []
  let walk (i : Ty) (elem : Ty) (more : List (Name × Ty)) (texts : List (String × String)) (source : String)
      (bound : String × String) (inits? : Option (String → String) := none) : Option StructDecl := do
    let values := optionals (("I", i) :: more)
    let inits := inits?.getD (functionInits (!copies.contains .none) (values.map fun (x, _, own) => (x, own)))
    let more := more ++ values.map fun (x, u, _) => ("Of" ++ x, u)
    let copying := if copies.contains .none then Copying.none else .explicit
    let listed := takeText self "self"
    let sd ← read elem (("I", i) :: more) (("AGAIN", takeText ((ts[1]?).getD .unknown) "self.rest") :: ("TAKEN", listed) ::
      texts ++ [("TAKE", takeText i "self.inner"), ("LEAST", bound.1), ("MOST", bound.2)])
      ([inits source, nextIterSource, boundsIterSource, takenIterSource] ++ walking copying ++ tested elem)
    pure { sd with copying, conformances := iteratorTraits copying }
  let tuple (ts : List Ty) := tupleOf ts
  let inner (i : Ty) := boundTexts i "self.inner"
  -- What holds the collection or the value that it takes the elements out of.
  let owning (u p : Ty) (source count : String) (copying : Copying) := do
    let sd ← read u [("P", p)] [("TAKEN", "self.__next__()"), ("LEAST", count), ("MOST", count)]
      ([source, nextIterSource, boundsIterSource, takenIterSource] ++ walking copying ++ tested u)
    pure { sd with copying, conformances := iteratorTraits copying }
  if let some (first, _) := referenceIterators.find? fun (g', h) => g == g' || g == h then
    let p ← ts.head?
    let (elem, size, origin, place) ← walkedParts? prog first p
    let place := place (if g == first then "self.at - 1" else "self.size - self.at")
    let view := isView p || p matches .listIter _ (.held ..)
    let sd ← read elem [("P", p)] [("SIZE", size), ("ORIGIN", origin), ("PLACE", place), ("TAKEN", "self._take()"),
        ("LEAST", "self.size - self.at"), ("MOST", "self.size - self.at")]
      ([listIterSource, copiedIterSource, boundsIterSource] ++ (if view then [measuredIterSource] else []) ++ if copyingOf prog elem == .none then [] else
        [copiedIterElement, nextIterSource, takenIterSource, listedIterSource] ++ tested elem)
    -- What a loop with a plain name sees may not change.
    let read := sd.methods.filterMap fun fd => if fd.name != "$show" then none else
      some { fd with name := "$read", origin := fd.origin.map (·.map fun o => { o with steps := o.steps.filter (!· matches .mut _) ++ [.mut false] }) }
    return { sd with methods := sd.methods ++ read, copying := .implicit
                     conformances := (if view then ["Sized", "IterableOwned"] else []) ++ iteratorTraits .implicit }
  -- An iterator over a text only shows it.
  if let some (m, _) := textIterKinds.find? (·.2 == g) then
    let p := match ← ts.head? with
      | .listIter t (.held _ o) => Ty.listIter t (.held .reading o)
      | t => t
    let u := if m == "codepoints" then codepointTy else if m == "bytes" then .num (.int .uint8)
      else if m == "grapheme_indices" then tuple [.int, p] else p
    let count := if m == "bytes" then "self.__len__()" else ""
    let sd ← read u [("P", p)] [("TAKEN", "self.__next__()"), ("LEAST", if count == "" then "0" else count), ("MOST", if count == "" then "-1" else count)]
      (textIterSources m ++ [nextIterSource, boundsIterSource, takenIterSource, copiedIterSource, listedIterSource])
    return { sd with copying := .implicit, conformances := (if m == "grapheme_indices" then [] else ["Sized"]) ++ iteratorTraits .implicit }
  match g, ts, elems with
  | "_OwnedIter", [.list u], _ => owning u (.list u) ownedIterSource "len(self.items)" .none
  | "_OwnedKeyIter", [t], _ => do owning (← collectionPart? prog "_KeyIter" t).1 t ownedKeySource "len(self.items._entries)" .none
  | "_OptionalIter", [t], _ | "_OwnedOptionalIter", [t], _ => do
    owning (← collectionElem? prog t) t (if g == "_OptionalIter" then optionalIterSource else ownedOptionalSource) "(1 if self.items.__bool__() else 0)" (if copies.contains .none then .none else .explicit)
  | "_ReversedRange", [u], _ => do
    let sd ← owning u u (if u matches .num (.float _) then reversedFloatSource else reversedRangeSource) "self._left" .implicit
    pure { sd with conformances := ["Sized", "RegisterPassable", "TrivialRegisterPassable"] ++ sd.conformances }
  | "_Enumerate", [i], [some u] => walk i (tuple [.int, u]) [] [] enumerateIterSource (inner i)
  | "_ZipIterator", is, us => do
    let us ← us.mapM id
    let types := (is.zipIdx.map fun (i, k) => (s!"I{k}", i)) ++ args.zipIdx.map fun (p, k) => (s!"P{k}", p)
    let each := is.zipIdx.map fun (i, k) => boundTexts i s!"self.inner{k}"
    let most := each.map fun (_, m) => if m == "-1" then "Int.MAX" else s!"({m} if {m} >= 0 else Int.MAX)"
    walk (is.headD .unknown) (tuple us) types (is.zipIdx.map fun (i, k) => (s!"TAKE{k}", takeText i s!"self.inner{k}"))
      (zipIterSource (!copies.contains .none) (args.map zipPart)) (leastText (each.map (·.1)), s!"(-1 if {leastText most} == Int.MAX else {leastText most})") (some id)
  | "_MapIterator", [i, f@(.fn (.cons _ conv _ .nil) r _)], _ =>
    walk i r [("F", f)] [("ARG", if conv == .owned then "x^" else "x")] mapIterSource (inner i)
  | "_FilterIterator", [i, f], some u :: _ => walk i u [("F", f)] [] filterIterSource ("0", (inner i).2)
  | "_TakeWhileIterator", [i, f], some u :: _ => walk i u [("F", f)] [] takeWhileIterSource ("0", "-1")
  | "_DropWhileIterator", [i, f], some u :: _ => walk i u [("F", f)] [] dropWhileIterSource ("0", "-1")
  | "_TakeIterator", [i], [some u] =>
    let (least, most) := inner i
    walk i u [] [] takeIterSource (s!"min({least}, self.left)", s!"min({most} if {most} >= 0 else self.left, self.left)")
  | "_DropIterator", [i], [some u] =>
    let (least, most) := inner i
    walk i u [] [] dropIterSource (s!"max({least} - self.left, 0)", s!"max({most} - self.left, 0) if {most} >= 0 else -1")
  | "_CycleIterator", [i], [some u] => walk i u [] [] cycleIterSource ("0", "-1")
  | "_CountIterator", [], _ => do
    let sd ← walk .int .int [] [] countIterSource ("0", "-1")
    pure { sd with copying := .implicit
                   conformances := ["IterableOwned", "RegisterPassable", "TrivialRegisterPassable"] ++ iteratorTraits .implicit }
  | "_RepeatIterator", [u], _ => walk u u [] [] repeatIterSource ("0", "-1")
  | "_ProductIterator", [i, j], [some a, some b] =>
    let (first, second, rest) := (inner i, boundTexts j "self.second", boundTexts j "self.rest")
    walk i (tuple [a, b]) [("J", j), ("A", a), ("B", b)] [] productIterSource
      (s!"{first.1} * {second.1} + (0 if self.asks else {rest.1})",
       s!"({first.2} * {second.2} + (0 if self.asks else {rest.2}) if {first.2} >= 0 and {second.2} >= 0 else -1)")
  | "_FlatIterator", [i], [some u] => do
    let [a, rest] ← tupleTypes? prog u | none
    let others ← tupleTypes? prog rest
    let (first, second) ← pairParts i
    let parts := (first, none) :: (← flatParts others.length second)
    let each := parts.zipIdx.map fun ((i, _), k) => (s!"I{k}", i)
    let pairs := parts.zipIdx.filterMap fun ((_, q), k) => q.map (s!"Q{k}", ·)
    let sd ← walk i (tuple (a :: others)) (each ++ pairs) [] (flatIterSource (!copies.contains .none) ((optionals each).map fun (x, _, own) => (x, own)) (others.length + 1)) (inner i) (some id)
    -- Its step takes two tuples apart, each in a hidden variable of its own.
    pure { sd with methods := sd.methods.map FunDecl.unshadow }
  | _, _, _ => none
where
  /-- Those of the named types `ts` that walk an `Optional`, with its type and whether they own it. -/
  optionals (ts : List (String × Ty)) : List (String × Ty × Bool) := ts.filterMap fun (x, t) => do
    let .struct s := t | none
    let own ← optionalWalk? t
    pure (x, openedTy s (← (← findStruct prog (typeName t)).fields.lookup "items"), own)
  /-- What `zip` is given for an argument of the type `t`. -/
  zipPart : Ty → ZipPart
    | .listIter t (.pointer ..) => if isOptionalTy t then .borrowedValue else if isIteratorTy t then .borrowed else .iterator
    | t => if (optionalWalk? t).isSome then .value else .iterator
  /-- The iterators that the pair of the type `t` holds. -/
  pairParts (t : Ty) : Option (Ty × Ty) := do
    let .struct s := t | none
    let fields := (← findStruct prog (typeName t)).fields
    pure (openedTy s (← fields.lookup "inner"), openedTy s (← fields.lookup "second"))
  /-- The `n` iterators that `product` made the one of the type `t` of, each with
  the type of the product that starts with it. -/
  flatParts : Nat → Ty → Option (List (Ty × Option Ty))
    | n + 1, t => do
      let .struct s := t | none
      if n == 1 then
        let (first, second) ← pairParts t
        return [(first, some t), (second, none)]
      let (first, second) ← pairParts (openedTy s (← (← findStruct prog (typeName t)).fields.lookup "inner"))
      return (first, some t) :: (← flatParts n second)
    | _, _ => none

end MojoGrimoire.Parse
