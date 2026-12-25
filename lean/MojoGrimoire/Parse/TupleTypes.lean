import MojoGrimoire.Parse.TraitDefaults
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.Parser
import MojoGrimoire.Print.Type
import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.TypeText
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Parse.LibraryTypes
import MojoGrimoire.Parse.SliceTypes

/-!
The declarations of the types of tuples that a program uses (#1332).

`Tuple[A, B]` is a struct with the fields `0` and `1` (`tupleName`), whose
values are built field by field. They are copied implicitly when those of
every element are, and only by `.copy()` when some element is copied so;
one element that cannot be copied leaves the tuple without copies. A tuple
is written, compared for equality and ordered when all its elements are.

A program names some of these types in its text, and others are those of
its tuple literals, which only inference finds
(`MojoGrimoire.Parse.inferRounds`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `t` may be the type of an element of a tuple: a type that the
program or the prelude declares, `None` among them. The type that a tuple
stands for need not be declared yet. -/
def elementTy (prog : Program) : Ty → Bool
  | .num _ | .bool | .string | .noneType => true
  | .struct s => isAppliedName s || (validTy prog (.struct s) && !isTraitTy prog (.struct s))
  | .list t | .array t _ => t != .noneType && elementTy prog t
  -- A pointer to what no variable holds says in its text all that it may point to (#2086).
  | t@(.listIter _ (.pointer _ .untracked)) | t@(.listIter _ (.pointer _ .static)) => validTy prog t
  | .listIter t (.pointer ..) | .listIter t (.held ..) | .listIter t (.view _) =>
    t == .struct "$text" || t == foreignText || elementTy prog t
  | t@(.fn ..) => (appliedGeneric? (match t with | .fn _ r _ => r | t => t)).isNone && validTy prog t
  | _ => false

/-- Whether values of the type `t` are ordered by `<`. -/
def ordered (prog : Program) : Ty → Bool
  | .noneType => false
  | t => conformsTo prog t "Comparable"

/-- Whether `t` is a type such as one of tuples that `declareTuple` has not
declared yet. -/
def undeclaredIn (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => isAppliedName s && !declaresStruct prog s
  | _ => false

/-- The generic types that can be those of keys when what they hold can be. -/
def keyGenerics : List Name := ["Tuple", "Optional", "Set", sharedOwner]

mutual
/-- Whether the type `t`, as a program writes it, can be that of the keys of a
dictionary or of the elements of a set (`keyTy`): one of the library when what
it holds can be, whether or not its struct is declared yet. -/
def Ty.writtenKey (prog : Program) : Ty → Bool
  | .fn ps r _ =>
    keyGenerics.contains ((appliedGeneric? r).getD "") && FnParams.writtenKeys prog ps &&
      (appliedGeneric? r != some "Set" || ps.types.all (copyingOf prog · != .none))
  | .list t | .array t _ => Ty.writtenKey prog t
  | .struct s => s == "StaticString" && builtinName prog s || s == staticName || keyTy prog (.struct s)
  | t => keyTy prog t

/-- Whether each of the types of `ps` is one of keys (`Ty.writtenKey`). -/
def FnParams.writtenKeys (prog : Program) : FnParams → Bool
  | .nil => true
  | .cons _ _ t ps => Ty.writtenKey prog t && FnParams.writtenKeys prog ps
end

mutual
/-- The type `t` with each tuple type written in it as the struct that it
names (`tupleName`), when all its arguments are types, and with `Slice`,
`StaticString` and `Codepoint` as the prelude's (`sliceTy`, `staticText`, `codepointTy`). -/
def Ty.withTuples (prog : Program) : Ty → Ty
  | .list t => .list (Ty.withTuples prog t)
  | .array t n => .array (Ty.withTuples prog t) n
  | .listIter t k => .listIter (Ty.withTuples prog t) k
  | .struct "Slice" => if builtinName prog "Slice" then sliceTy else .struct "Slice"
  | .struct "StaticString" => if builtinName prog "StaticString" then staticText else .struct "StaticString"
  | .struct "Codepoint" => if builtinName prog "Codepoint" then codepointTy else .struct "Codepoint"
  | .fn ps r effect =>
    let keys := ps.types.head?.any (Ty.writtenKey prog)
    -- What such a type holds decides, though its struct may come later.
    let known := ps.types.head?.any fun | .fn _ r _ => keyGenerics.contains ((appliedGeneric? r).getD "") | _ => false
    let ps := FnParams.withTuples prog ps
    if appliedGeneric? r == some "Tuple" && ps.types.all (elementTy prog) then
      tupleOf ps.types
    else if appliedGeneric? r == some "Optional" && ps.types.length == 1 && ps.types.all (elementTy prog) then
      optionalOf (ps.types.headD .noneType)
    else if let (some "StaticTuple", [t, n]) := (appliedGeneric? r, ps.types) then
      match typeNumber? n with
      | some k => if elementTy prog t && staticElement prog 64 t then .struct (staticTupleName (Print.tyText t) k) else hiddenTy "$indexType"
      | none => .fn ps r effect
    else if let (some "IndexList", [n]) := (appliedGeneric? r, ps.types) then
      (typeNumber? n).elim (.fn ps r effect) fun k => .struct (indexListName k)
    else if let (some "BitSet", [n]) := (appliedGeneric? r, ps.types) then
      (typeNumber? n).elim (.fn ps r effect) fun k => .struct (appliedName "BitSet" [toString k])
    else if let some g := (appliedGeneric? r).filter fun g => libraryTakes g ps.types.length && ps.types.all (elementTy prog) then
      if ["Dict", "DictEntry", "Set", "Counter"].contains g && !(keys || !known && ps.types.head?.any fun k => undeclaredIn prog k || keyTy prog k) then hiddenTy "$indexType"
      else if g == "BinaryHeap" && !(ps.types.head?.any fun k => undeclaredIn prog k || ordered prog k && copyingOf prog k != .none) then
        hiddenTy "$indexType"
      else if g.startsWith "_" then iteratorOf g ps.types
      else .struct (appliedName g (ps.types.map Print.tyText))
    else .fn ps (Ty.withTuples prog r) effect
  | t => t

/-- The parameters `ps` with their types as `Ty.withTuples` gives them. -/
def FnParams.withTuples (prog : Program) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.withTuples prog t) (FnParams.withTuples prog ps)
end

/-- The expression `e`, where `T(…)` that stands for a call of a method of the
type `T` (`staticMark`) is that call. -/
def staticCall (e : Expr) : Expr :=
  match e with
  | .list (.struct s) [.call f args] =>
    if f.startsWith staticMark then .method (.var s) (f.drop staticMark.length).toString args else e
  | e => e

/-- The function `fd` with the tuple types in it as structs. -/
def FunDecl.withTuples (prog : Program) (fd : FunDecl) : FunDecl :=
  FunDecl.mapIn (Ty.withTuples prog) staticCall fd

/-- The program `prog` with the tuple types that it writes as structs. -/
def namesTuples (prog : Program) : Program :=
  let prog' := mapFuns prog (FunDecl.withTuples prog)
  { prog' with
    structs := prog'.structs.map fun sd =>
      { sd with fields := sd.fields.map fun (f, t) => (f, Ty.withTuples prog t)
                replacedInits := sd.replacedInits.map (FunDecl.withTuples prog) }
    defaults := prog.defaults.map fun (key, ds) =>
      (key, ds.map fun (x, e) => (x, Expr.mapIn (Ty.withTuples prog) id e)) }

/-- The arguments of the applied type named `s`, such as the types of the
elements of a tuple, read from the text of the name as from a program's. -/
def appliedArguments (prog : Program) (s : Name) : Option (List Ty) := do
  let toks ← (lex (heldStruct s)).toOption
  -- The origin parameters that the text names, and the structs that take them.
  let slots := (heldSlotsIn toks).map fun o => (o, PointerKind.same [openRoot o])
  let taking := if slots.isEmpty then [] else prog.markers.filterMap fun (x, m) =>
    if m.refs.isEmpty then none else
    some (x, m.refs.map fun (o, _) => HeldSlot.mk ((o.dropPrefix? "Self.").elim o (·.toString)) (some (.same [])) .either)
  let read := (ty (expr toks.length) (fun _ p => p) (2 * toks.length + 2)).run
    { textState s toks with library := true, originParams := slots, ownOrigins := slots, heldStructs := taking }
  let (.fn ps r _, _) ← read.toOption | none
  guard (appliedGeneric? r).isSome
  -- `None` is a value where a program writes a type, and the type of an
  -- element that is one.
  let ts := ps.types.map fun t => if t == .unknown then .noneType else t
  let ts := ts.map fun t => Ty.withTuples prog (Ty.bindBuiltin prog t)
  pure (if slots.isEmpty then ts else (closedTypes ts).map (openedTy s))

/-- The function that hashes the keys of a dictionary or the elements of a set,
as the name of their type inside another gives it. -/
def hashBuilderText : String :=
  "DefaultHashBuilder[std.hash._ahash.AHasher[[0, 0, 0, 0] : SIMD[DType.uint64, 4]]]"

/-- The name of the dictionaries or the sets `g`, declared in the module `m`,
of the types named `args`, `depth` types deep. Inside another type it says
where it is declared, from two types deep on, and how it hashes. The
name of a set always says the latter. -/
def tableText (depth : Nat) (m g : String) (args : List String) : String :=
  let hash := if depth ≥ 1 then ["std.hash.hasher." ++ hashBuilderText]
    else if g == "Set" then ["Hasher=" ++ hashBuilderText] else []
  s!"{namedInModule depth m g}[{", ".intercalate (args ++ hash)}]"

/-- The name of the struct `s`, `depth` types deep in that of another, `fuel`
applied types deep at most: that of an optional value names what it can hold,
and that of a tuple or a variant its types, which it does not say inside
another type. A `StaticString` is named as the view that it is. A struct with
parameters has the name that says them (`Program.shownName`), and deep in
another type a struct of the program names its file. -/
def structText (prog : Program) : Nat → Nat → Name → Option String
  | 0, _, _ => none
  | fuel + 1, depth, s =>
    if isVectorName s then some s else
    if isTupleName s && depth ≥ 1 then
      some (namedInModule depth "std.builtin.tuple" "Tuple" ++ "[<unprintable>, {}]")
    else if isVariantName s && depth ≥ 1 then
      some (namedInModule depth "std.utils.variant" "Variant" ++ "[<unprintable>, {}]")
    else if isBitSetTy (.struct s) then do
      let [n] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"BitSet[{← typeNumber? n}]"
    else if isSequenceTy (.struct s) then do
      let [k] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"{(genericOf? s).getD ""}[{← typeText (structText prog fuel) 1 k}]"
    else if isCounterTy (.struct s) then do
      let [k] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"Counter[{← typeText (structText prog fuel) 1 k}]"
    else if isIndexListName s then do
      let [n] ← appliedArguments prog s | none
      let n ← typeNumber? n
      pure (if depth == 0 then s!"IndexList[{n}, int64]" else
        s!"{namedInModule depth "std.utils.index" "IndexList"}[{n} : SIMD[DType.int, 1], DType.int64]")
    else if isStaticTupleName s then do
      let [t, n] ← appliedArguments prog s | none
      let size := toString (← typeNumber? n) ++ if depth ≥ 1 then " : SIMD[DType.int, 1]" else ""
      pure s!"{namedInModule depth "std.utils.static_tuple" "StaticTuple"}[{← typeText (structText prog fuel) (depth + 1) t}, {size}]"
    else if isTupleName s || isOptionalName s || isVariantName s || ownsValue s then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      let g := if isTupleName s then "Tuple" else if isVariantName s then "Variant"
        else if isOptionalName s then namedInModule depth "std.collections.optional" "Optional"
        else if genericOf? s == some sharedOwner then namedInModule depth "std.memory.arc_pointer" sharedOwner
        else namedInModule depth "std.memory.owned_pointer" singleOwner
      pure s!"{g}[{", ".intercalate args}]"
    else if isKeywordDictTy (.struct s) then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      pure s!"{namedInModule depth "std.collections.dict" "StringDict"}[{", ".intercalate args}]"
    else if genericOf? s == some "Dict" || genericOf? s == some "Set" then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      let (m, g) := if genericOf? s == some "Set" then ("std.collections.set", "Set") else ("std.collections.dict", "Dict")
      pure (tableText depth m g args)
    else if s == staticName then
      some (namedInModule depth "std.collections.string.string_span" "StringSpan" ++ "[{}, {}]")
    else if s == sliceTyName then some (namedInModule depth "std.builtin.builtin_slice" "Slice")
    else if s == codepointName then
      some (namedInModule depth "std.collections.string.codepoint" "Codepoint")
    else do
      guard (depth ≤ 1 || (findStruct prog s).isSome)
      let name := prog.shownName s
      guard (name != "")
      pure (namedInModule depth (prog.moduleOf s) name)

/-- The name of the type `t` in the text of an error that says what a dictionary
or an optional value holds: that inside the name of another type. -/
def heldTyText (prog : Program) (t : Ty) : String :=
  (typeText (structText prog 64) 1 t).getD (Print.tyText t)

/-- The element `k` of the tuple named `x`. -/
def tuplePart (x : Name) (k : Nat) : Expr := .place (.field (.var x) (toString k))

/-- The method `m` of the tuples named `s`, which compares them with
another, with the body `body`. -/
def tupleComparison (s m : Name) (body : List Stmt) : FunDecl :=
  ⟨m, [⟨.read, "self", holderTy s⟩, ⟨.read, "other", holderTy s⟩], .bool, body, none, false⟩

/-- The comparisons of the tuples of `n` elements named `s` for equality:
the elements are compared in order, up to the first that differs. -/
def tupleEquality (s : Name) (n : Nat) : List FunDecl :=
  let test (op : BinOp) (found last : Bool) := (List.range n).map (fun k =>
    Stmt.ifElse (.binary op (tuplePart "self" k) (tuplePart "other" k)) [.ret (some (.bool found))] []) ++
      [.ret (some (.bool last))]
  [tupleComparison s "__eq__" (test .ne false true), tupleComparison s "__ne__" (test .ne true false)]

/-- The ordering of the tuples of `n` elements named `s`: the first
elements that differ decide. -/
def tupleOrder (s : Name) (n : Nat) : List FunDecl :=
  let order (m : Name) (op : BinOp) (equal : Bool) := tupleComparison s m <|
    (List.range n).flatMap (fun k =>
      [Stmt.ifElse (.binary op (tuplePart "self" k) (tuplePart "other" k)) [.ret (some (.bool true))] [],
       .ifElse (.binary op (tuplePart "other" k) (tuplePart "self" k)) [.ret (some (.bool false))] []]) ++
      [.ret (some (.bool equal))]
  [order "__lt__" .lt false, order "__le__" .lt true, order "__gt__" .gt false, order "__ge__" .gt true]

/-- The method that writes a tuple of `n` elements, whose type is named
`s`: `(1, True)`, `(7,)` or `()`. -/
def tupleWriter (s : Name) (n : Nat) : FunDecl :=
  let parts := (List.range n).flatMap fun k =>
    (if k == 0 then [] else [Expr.str ", "]) ++ [tuplePart "self" k]
  let parts := .str "(" :: .str "" :: parts ++ .str "" :: (if n == 1 then [.str ","] else []) ++ [.str ")"]
  ⟨"write_to", [⟨.read, "self", holderTy s⟩, ⟨.mutable, "writer", .struct writerName⟩], .noneType,
    writeParts parts, none, false⟩

/-- The struct of the tuples named `s`, whose elements have the types
`ts`. -/
def tupleDecl (prog : Program) (s : Name) (ts : List Ty) : StructDecl :=
  let copies := ts.map (copyingOf prog)
  let n := ts.length
  let writes := ts.all (printable prog)
  let equal := ts.all fun t => t != .noneType && equatable prog t
  let order := equal && ts.all (ordered prog)
  { name := s, fields := ts.zipIdx.map fun (t, k) => (toString k, t)
    copying := if copies.contains .none then .none
      else if copies.contains .explicit then .explicit else .implicit
    fieldwiseInit := true, init := none, deinit := none
    methods := ⟨"__len__", [⟨.read, "self", holderTy s⟩], .int, [.ret (some (.int n))], none, false⟩ ::
      (if writes then [tupleWriter s n] else []) ++ (if equal then tupleEquality s n else []) ++
      (if order then tupleOrder s n else [])
    conformances := ownTraits prog ts ++ ["Sized"] ++
      ["Writable", "Defaultable", "RegisterPassable"].filter (fun k => ts.all fun t => conformsTo prog t k && (k != "Writable" || t != .noneType)) ++
      (if order then ["Comparable", "Equatable"] else if equal then ["Equatable"] else []) ++
      (if ts.all (hashable prog) then ["Hashable"] else []) }

/-- The program `prog` with the tuples or the optional values named `s`
declared after its own, the types of what they hold first; `fuel` bounds how types nest.
These may name `beside`, declarations that the program will have. -/
def declareTuple (beside : List StructDecl := []) : Nat → Program → Name → Program
  | 0, prog, _ => prog
  | fuel + 1, prog, s =>
    let s := heldStruct s
    if prog.structs.any (·.name == s) then prog else
    if s == sliceTyName then
      let prog := [optionalName "Int", sliceIndicesName].foldl (declareTuple beside fuel) prog
      { prog with
        structs := prog.structs ++ [sliceDecl.get]
        order := if prog.order.isEmpty then [] else
          prog.order ++ [.struct prog.structs.length sliceDecl.get.defaultMembers] }
    else
    match if [hasherName, anyHasherName, writerName, neverName, staticName, codepointName].contains s || isVectorName s || isTemplateName s then some []
      else appliedArguments { prog with structs := prog.structs ++ beside } s with
    | none => prog
    | some ts =>
      let inner := ((ts.flatMap Ty.structNames).map heldStruct).filter isAppliedName ++ libraryParts s ts
      let prog := inner.foldl (declareTuple beside fuel) prog
      let all := { prog with structs := prog.structs ++ beside }
      -- Two types may name each other.
      let held := heldTyText all (ts.headD .unknown)
      if prog.structs.any (·.name == s) || unfitDecl all s ts held then prog else
      let sd := if isOptionalName s then
          let sd := optionalDecl all s (ts.headD .unknown) held
          if ts.all (hashable all) then { sd with conformances := sd.conformances ++ ["Hashable"] } else sd
        else (libraryDecl all s ts held).getD (tupleDecl all s ts)
      { prog with
        structs := prog.structs ++ [sd]
        markers := if (slotsOf s).isEmpty then prog.markers else
          prog.markers ++ [(s, { refs := (slotsOf s).map fun o => (o, [⟨openRoot o, []⟩]) })]
        order := if prog.order.isEmpty then [] else
          prog.order ++ [.struct prog.structs.length sd.defaultMembers] }

/-- The names of the types of tuples in the declarations and the bodies of
the program. -/
def programTuples (prog : Program) : List Name :=
  let signature (fd : FunDecl) := fd.params.flatMap (Ty.structNames ·.ty) ++ Ty.structNames fd.error ++ Ty.structNames fd.result
  let declared := prog.funs.flatMap signature ++ prog.structs.flatMap fun sd =>
    sd.fields.flatMap (Ty.structNames ·.2) ++ (sd.init.map signature).getD [] ++ sd.methods.flatMap signature
  -- A static call `T.m(…)` names the type `T`, and so do `f[T](…)` and `Array[T, n]()`.
  let called := (programCallNames prog).flatMap fun f =>
    let types := if isInstance prog f then ((decodeInstance f).map (·.2)).getD [] else if f.startsWith "Array[" then [f] else []
    if !types.isEmpty then ((appliedArguments prog (tupleName types)).getD []).flatMap Ty.structNames else
    if let some op := stringOp f then Ty.structNames op.signature.result
    else [if f.contains '$' then (calleeMethod f).elim f (·.1) else f]
  ((declared ++ called).filter isAppliedName).eraseDups

/-- The program `prog`, before inference, with the types of tuples that it
writes declared, whether or not it holds any tuple literal. -/
def writtenTuples (prog : Program) : Program :=
  let prog := namesTuples prog
  (programTuples prog).foldl (declareTuple [] 64) prog

end MojoGrimoire.Parse
