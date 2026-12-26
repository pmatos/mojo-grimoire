import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.VariantCreation
import MojoGrimoire.Parse.OptionalValues
import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.UntypedOperands
import MojoGrimoire.Parse.PointerInfer

/-!
Dictionary literals, and the operators `in` and `not in` (#1770).

Where a type of dictionaries is expected, each key and each value of a
literal takes its type. Elsewhere the first pair alone gives the types.
`a in b` is the method `__contains__` of `b`, whose operand `a` is
evaluated first.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What makes the hashers of the table type `t`, if that names it (#2056). -/
def tableBuilders (prog : Program) (t : Ty) : List Ty :=
  ((appliedArguments prog (typeName t)).getD []).filter isHashBuilder

/-- Whether the values that `elements` gives fit the types `ts` in order: each
has that type, or becomes a value of it as an argument does. A tuple must have
it by itself: its elements do not convert. An array has as many elements as the
type says, and no literal of a list has a text for a number, or a number for a text. -/
def TyEnv.fitAll (prog : Program) (env : TyEnv) (ts : List Ty) (elements : List Ty → List (Expr × Option Ty)) : Bool :=
  let sized (t : Ty) := t matches .array ..
  let own := if ts.any fun t => isTupleTy t || t matches .list _ | .array .. then elements [] else []
  let mixed (t u : Ty) := t.isNum && u == .string || t == .string && u.isNum
  (ts.zip own).all (fun (t, r) => match t, materialized r.1 r.2 with
    | .array t n, some (.array u m) => n == m && !mixed t u
    | .list t, some (.array u _) => !mixed t u
    | t, u => !isTupleTy t || u == some t) &&
  (ts.zip (elements ts)).all fun (t, e, u) =>
    u == some t || !sized t && (argConversions (env.resArg prog e u) ⟨.owned, "x", t⟩).isSome

/-- The parameters of the initializer of the struct `t` that the program
declares: none for one without an initializer, whose creation is the error
that the call gives. -/
def initParams? (prog : Program) (t : Ty) : Option (List Param) := do
  let .struct s := t | none
  guard (!isAppliedName s)
  let sd ← findStruct prog s
  if sd.init.isNone && !sd.fieldwiseInit then return []
  pure (← (callSig prog s).toOption).params

/-- The dictionary literal with the `n` keys and `n` values that `elements`
gives, inferred where the types it takes are expected of them, where the
type `exp` is expected of the literal; a type parameter expects none, for the
literal, its keys or its values. One that does not fit them leaves the
literal with no type, and a struct with no initializer is one without its argument. -/
def dictLiteral (prog : Program) (env : TyEnv) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let open_ (t : Ty) := isArchetype prog (typeName t)
  let elements := fun ts => if exp == .unknown then
      let es := elements ts
      env.heldTogether prog (es.take n) ++ env.heldTogether prog (es.drop n)
    else elements ts
  let own (k : Nat) : Option Ty := (elements [])[k]?.bind fun r => (materialized r.1 r.2).filter (· != Ty.unknown)
  let known := (dictTypes? prog exp).map fun (k, v) =>
    ((if open_ k then own 0 else none).getD k, (if open_ v then own n else none).getD v)
  let types : Option (Ty × Ty) := known.orElse fun _ => do
    guard (exp == .unknown || open_ exp)
    pure (← own 0, ← own n)
  let expected := fun (k, v) => List.replicate n k ++ List.replicate n v
  match types.filter fun ts => keyTy prog ts.1 && copyingOf prog ts.1 != .none && copyingOf prog ts.2 != .none && env.fitAll prog (expected ts) elements with
  | some (k, v) =>
    let t := holdingTy (appliedName "Dict") ([k, v] ++ tableBuilders prog exp)
    let es := (elements (expected (k, v))).map (·.1)
    (.call (methodCallee (typeName t) literalMethod) [.list (.list k) (es.take n), .list (.list v) (es.drop n)],
      some t)
  | none =>
    if (findStruct prog (typeName exp)).any fun sd => sd.init.isNone && !sd.fieldwiseInit && !isAppliedName sd.name then (construction exp [], some exp) else
    (.call dictCall ((elements []).map Prod.fst), none)

/-- The callee that stands for a dictionary of a known type: its first argument is an
empty one of that type, and the others are the keys and then the values. -/
def dictOfCall : Name := "$dictOf"

/-- The type of the elements of the sets of the type `t`, if the program
declares it. -/
def setType? (prog : Program) (t : Ty) : Option Ty := do
  let .struct s := t | none
  guard (isSetTy t)
  let .list u ← (findStruct prog s).bind (·.fields.lookup entriesField) | none
  pure (openedTy s u)

/-- The set of the type `t` that holds the elements `es` of the type `u`,
which must be copied. -/
def setValue (prog : Program) (t : Ty) (u : Ty) (es : List (Expr × Option Ty)) : Expr × Option Ty :=
  if es.isEmpty then (construction t [], some t) else
  if copyingOf prog u == .none then (.call setCall (es.map Prod.fst), none) else
  (.call (methodCallee (typeName (holdingTy (appliedName "SetLiteral") (.array u es.length :: tableBuilders prog t))) "$of")
    (es.map (borrowedTransfer ·.1)), some t)

/-- Whether `e` is a literal of a list or an array. -/
def listLiteral (e : Expr) : Bool := e matches .list .. | .withDrops (.list ..) ..

/-- The set that the type `t`, of elements of the type `u`, makes of the `n`
arguments that `elements` gives: of one list or literal of an array, a set of its
elements, and otherwise of the arguments themselves. -/
def setCreation (prog : Program) (t u : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let ofList := n == 1 && (elements []).head?.any fun
    | (_, some (.list v)) => v == u || v == .int
    | (e, some (.array v _)) => listLiteral e && (v == u || v == .int)
    | _ => false
  if ofList then (.call (methodCallee (typeName t) "$from") ((elements [.list u]).map (borrowedTransfer ·.1)), some t)
  else setValue prog t u (elements (List.replicate n u))

/-- What the type `t`, if it is one of sets, makes of the `n` arguments that
`elements` gives (`setCreation`). An array that is no literal is no element of
another type. -/
def setOfType? (prog : Program) (t : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) :=
  (setType? prog t).map fun u =>
    let es := elements []
    if es.any fun (e, v) => v.any (· matches .array ..) && !(u matches .array ..) && !listLiteral e then
      (.call (noMatchName (methodCallee (typeName t) "__init__")) (es.map (borrowedTransfer ·.1)), some t)
    else setCreation prog t u n elements

/-- The type of the sets whose elements are `n` of those that `elements`
gives, which take one type together. -/
def setOf? (prog : Program) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) : Option (Ty × Ty) := do
  let (_, some (.array u _)) := literalResult .unknown .unknown fun u => elements (List.replicate n u) | none
  let u := (materialized (.int 0) (some u)).getD u
  guard (keyTy prog u && copyingOf prog u != .none)
  pure (holdingTy (appliedName "Set") [u], u)

/-- Whether the elements `es` of a literal mix literals of integers and of
other numbers, with no number among them whose type they could take. -/
def mixedNumbers (es : List (Expr × Option Ty)) : Bool :=
  let ts := es.filterMap fun r => r.2.filter Ty.isNum
  ts.any (some · != ts.head?)

/-- The braces `{capacity = n, …}` where a dictionary or a deque of the type `exp` is
expected, with the `names` before what `elements` gives: a value with that size. Other
names, and values of other types, make none. -/
def sizedBraces? (exp : Ty) (names : List (Option Name)) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) := do
  let sizes := (genericOf? (typeName exp)).elim [] sizeKeywords
  guard (!sizes.isEmpty && names.Nodup && names.all fun x => sizes.any (some ·.1 == x))
  let type (x : Option Name) := if sizes.any fun (y, e) => some y == x && e matches .bool _ then Ty.bool else .int
  let es := (elements (names.map type)).map (splitKeyword ·.1 |>.2)
  guard (((elements []).zip names).all fun (r, x) => (materialized (splitKeyword r.1).2 r.2) == some (type x))
  pure (.call (methodCallee (typeName exp) "$sized") (sizes.map fun (y, e) => ((names.idxOf? (some y)).bind (es[·]?)).getD e),
    some exp)

/-- The value that `{e}` makes where a struct with an `@implicit` initializer that has
parameters in brackets is expected: the one that `e` converts to. -/
def openCreation? (prog : Program) (exp : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) := do
  let .struct s := exp | none
  let sd ← findStruct prog s
  guard (n == 1 && sd.implicitInits.contains openInitPlace)
  converted? prog exp (← (elements [.unknown]).head?)

/-- The set literal of the `n` elements that `elements` gives, where the
type `exp` is expected: a value of that type, made as a call of it is, or a
set whose elements take one type together. Those that cannot, among them
tuples of different types, are an error as in a list, and empty braces of no
expected type have none, as an empty list has. Where a list is expected they are an empty one, and
where a tuple is, its elements (`bracedElements?`).
Those of an optional value give the arguments of its initializer, and those of a struct may leave out
the ones with a default value. -/
def setLiteral (prog : Program) (env : TyEnv) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  if let some u := heldTy? prog exp then
    let r := optionalCreation exp u n fun u => elements (List.replicate n u)
    if n == 0 || n == 1 && (elements [u]).all fun r => materialized r.1 r.2 == some u then r else (.call setCall ((elements []).map Prod.fst), none)
  else if let some u := setType? prog exp then
    let es := elements (List.replicate n u)
    if env.fitAll prog (List.replicate n u) elements then setValue prog exp u es
    else (.call setCall (es.map Prod.fst), none)
  else if let some us := variantTypes? prog exp then variantCreation prog exp us (elements [])
  else if let some r := bracedElements? prog exp n elements then r
  else if exp.isNum && n == 1 then (elements [exp]).headD (.call setCall [], none)
  else if let some r := openCreation? prog exp n elements then r
  else if let some sig := initParams? prog exp then (construction exp ((elements (sig.map (·.ty))).map Prod.fst ++ defaultArgs prog (typeName exp ++ ".__init__") n), some exp)
  else if n == 0 && !(exp matches .array ..) then
    if exp matches .list _ then (.list exp [], some exp) else if (dictTypes? prog exp).isSome then (construction exp [], some exp) else (.list .unknown [], none)
  else if exp != .unknown then (.call setCall ((elements []).map Prod.fst), none)
  else
    let elements := fun ts => env.heldTogether prog (elements ts)
    let es := (mergedElems (elements (List.replicate n .unknown))).map unsettledElement
    if es.any (namesSeveral ·.1) then (.list .unknown (es.map Prod.fst), none) else
    -- Views of several places have one type, which each of them takes.
    let view := es.head?.bind (·.2) |>.filter fun t => t matches .listIter _ (.held ..) && es.all (·.2 == some t) && keyTy prog t
    if let some t := view then
      setValue prog (holdingTy (appliedName "Set") [t]) t (es.map fun (e, _) => (.list t [e], some t))
    else
    let own := (elements []).map fun r => materialized r.1 r.2
    let mixedTuples := (own.head?.join.any isTupleTy) && own.any (some · != own.head?)
    if mixedNumbers es || mixedTuples then (.list .unknown (es.map Prod.fst), none) else
    match setOf? prog n elements with
    | some (t, u) => setValue prog t u (elements (List.replicate n u))
    | none => (.call setCall ((elements []).map Prod.fst), none)

/-- What `a in b` is where `a` has no type of its own and `b` has one: a text takes a view of any origin, and
braces with names are no number and no text (#1595). -/
def untypedSought? (a b : Expr × Option Ty) : Option Expr := do
  let t ← b.2
  if startsExpected a.1 then
    guard (textTy (some t) || viewsText (some t))
    return .call (CaseFault.unbound "__contains__").callee []
  guard (isUntypedBraces a.1 && !(t matches .struct _ | .list (.struct _) | .array (.struct _) _ | .listIter (.struct _) _))
  return .call chainMisfit (bracedValues a.1)

/-- `a in b` on the operands that `elements` gives: the method
`__contains__` of a struct, a search among the elements of a list, an array, a
view or a tuple, or for a text in another. A number holds itself alone. The
elements must be comparable. One of pointers calls the method of the list or the array. -/
def containsCall (prog : Program) (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let [a, b] := (elements []).map shownViews | none
  -- Nothing gives an empty literal a type.
  if b matches (.list .unknown [], _) then return (.call (CaseFault.type "_").callee [], none)
  if let some (s, fd) := declaredMethod prog b.2 "__contains__" then
    let expected := ((fd.params[1]?).map (·.ty)).getD .unknown
    if isUntypedBraces a.1 && !(expected matches .struct _) then return (.call chainMisfit (bracedValues a.1), none)
    let a := if isTupleTy expected then a else (elements [expected]).headD a
    return (.call (methodCallee s "__contains__" true) [borrowedTransfer a.1, borrowedTransfer b.1], some fd.result)
  if let some e := untypedSought? a b then return (e, none)
  let textIn (a b : Expr × Option Ty) : Expr × Option Ty :=
    if isMethodRef a.1 then (.call chainMisfit [], none) else if isSeveralRef a.1 then severalAsText a.1 else
    (.call "$textIn" [borrowedTransfer (ownText a).1, borrowedTransfer (ownText b).1], some .bool)
  let search (row t : Ty) : Option (Expr × Option Ty) :=
    if !equatable prog t then
      if (materialized a.1 a.2).any (· != t) && (heldTy? prog t).isNone && !(findStruct prog (typeName t)).any (!·.implicitInits.isEmpty) then some (.call chainMisfit [], none) else
      some (.call (unmetCallee (unprovenMethod prog row "__contains__") "__contains__") [borrowedTransfer b.1, borrowedTransfer a.1], some .bool) else do
      let [a, b] := elements [t, row] | none
      if holdsPointer t then
        let p := match b.1 with | .place p => p | e => .deref "$refView" e
        return (.method p "__contains__" [borrowedTransfer a.1], some .bool)
      some (.call (methodCallee (appliedName "Contains" [Print.tyText row, Print.tyText t]) "$of")
        [borrowedTransfer a.1, borrowedTransfer b.1], some .bool)
  match ← materialized b.1 b.2 with
  | .list t =>
    if isTextSpan t then pure (.call (stringCallee GatherOp.has.method) [borrowedTransfer b.1, borrowedTransfer a.1], some .bool)
    else search (.list t) t
  | .array t n => search (.array t n) t
  | row@(.listIter t (.view _)) =>
    if isTextSpan row then return textIn a b
    let [a, _] := elements [t, row] | none
    if equatable prog t && a.2 == some t then search (.listIter t (.view .inferred)) t else
    let p := match b.1 with | .place p => p | e => .deref "$refView" e
    some (.method p (noMatchName "__contains__") [borrowedTransfer a.1], none)
  | .string => pure (textIn a b)
  | .num _ => pure (.binary .eq a.1 b.1, some .bool)
  | t => do
    if viewsText (some t) then return textIn a b
    if isSequenceTy t then
      return ← search t (← (← declaredMethod prog t "append").2.params[1]?).ty
    -- The name of a type is no value that has elements (#1596).
    if isTypeValueTy t && lackedMethod prog t "__contains__" matches .typeMismatch .. then
      return (.call chainMisfit [], none)
    guard (isTupleTy t)
    let u ← materialized a.1 a.2
    -- Only a value of the type of an element is looked for.
    if !equatable prog u then return (.list (.list (literalTy 0)) [], some .bool)
    inTuple prog elements u t

/-- What the callee `f` of a literal in braces, of `in` or of the type `Set`
stands for, with `n` arguments that `elements` gives, where the type `exp`
is expected, if it is one. An argument that a request for memory or a pointer names
keeps its name (`layoutValue`, `typedArguments`). -/
def bracesValue (prog : Program) (env : TyEnv) (f : Name) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  -- The argument of `hash` has the type that it has by itself.
  let exp := if exp == .struct "Hashable" then .unknown else exp
  if (keywordName? f).isSome then (elements [exp]).head?.map fun (e, t) => (.call f [e], t)
  else if f == layoutCall then
    if (ownedBy? prog layoutOwner exp).isSome then some (layoutValue exp (elements (List.replicate n .int)))
    -- A pointer is made in braces as by the name of its type.
    else if namesPlaces exp then
      some (env.settle prog (.list exp (typedArguments exp ((elements (List.replicate n .int)).map (·.1))), some exp))
    else none
  else if f == namedBraces || f == askedBraces then
    let values := (elements []).map (·.1)
    let names := (values.take (if f == askedBraces then n - 1 else n)).map (splitKeyword · |>.1)
    -- `{value=x}` for an optional value is `{x}`.
    if names == [some "value"] && isOptionalTy exp then
      some (setLiteral prog env exp 1 fun ts => (elements ts).map fun r => ((splitKeyword r.1).2, r.2))
    else sizedBraces? exp names elements <|> some (bracesWithNames exp (f == askedBraces) values)
  else if f == dictCall then some (dictLiteral prog env exp (n / 2) elements)
  else if f == dictOfCall then
    let t := ((elements []).head?.bind (·.2)).getD exp
    some (dictLiteral prog env t (n / 2) fun ts => (elements (.unknown :: ts)).tail)
  else if f == setCall then some (setLiteral prog env exp n elements)
  else if f == inCall then containsCall prog elements
  else if f == notInCall then (containsCall prog elements).map fun (e, t) => (.unary .not e, t)
  else if f == setTypeCall then
    let elements := fun ts => env.heldTogether prog (elements ts)
    let es := elements []
    if es.any fun r => (splitKeyword r.1).1.any (!["copy", "move"].contains ·) then
      some (.call (noMatchName "Set") (es.map fun r => (splitKeyword r.1).2), none) else
    match n, es.head?.bind fun r => r.2.filter fun t => !(t matches .array ..) || listLiteral r.1 with
    | 1, some (.list u) => some (setCreation prog (holdingTy (appliedName "Set") [u]) u n elements)
    | 1, some (.array u _) =>
      let u := (materialized (.int 0) (some u)).getD u
      some (setCreation prog (holdingTy (appliedName "Set") [u]) u n elements)
    -- A set takes its elements out of a list, and an iterator is no element.
    | _, u =>
      (if n == 1 && u.any (fun u => (rangeType? u).isSome || isIteratorTy u) then none else
        (setOf? prog n elements).map fun (t, u) => setCreation prog t u n elements) <|>
      some (.call (noMatchName "Set") (es.map (borrowedTransfer ·.1)), none)
  else none

/-- The value that `T(e₁, …, eₙ)` makes when `t` is a type of tuples, of
optional values or of the library (`libraryInit`). Its arguments are
inferred with the types that they are expected to have by `typed`, or for
parameters by `passed`. -/
def appliedCreation (prog : Program) (t : Ty) (n : Nat) (typed : List Ty → List (Expr × Option Ty))
    (passed : List Param → List Expr) : Option (Expr × Option Ty) :=
  if (ownedBy? prog layoutOwner t).isSome then some (layoutValue t (typed (List.replicate n .int))) else
  if let some r := ownerOf? prog t (.mk fun _ => typed (List.replicate n .unknown)) then some r else
  if let some us := tupleTypes? prog t then some (tupleCreation prog t us (typed us)) else
  if let some u := heldTy? prog t then
    some (optionalCreation t u n fun u => typed (List.replicate n u))
  else if let some us := variantTypes? prog t then some (variantCreation prog t us (typed []))
  else setOfType? prog t n typed <|> emptyPlace? t n <|> (libraryInit prog t).map fun ps => (construction t (passed ps), some t)

end MojoGrimoire.Parse
