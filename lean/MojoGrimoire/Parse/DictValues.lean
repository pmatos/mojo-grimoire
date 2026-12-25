import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.OptionalValues
import MojoGrimoire.Parse.Compared
import MojoGrimoire.Parse.OverloadCalls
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

/-- The types of the keys and of the values of the dictionaries of the type
`t`, if the program declares it. -/
def dictTypes? (prog : Program) (t : Ty) : Option (Ty × Ty) := do
  guard (isDictTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  let sd ← findStruct prog entry
  pure (← sd.fields.lookup "key", ← sd.fields.lookup "value")

/-- The type of the keys of the counters of the type `t`, if the program
declares it. -/
def counterKey? (prog : Program) (t : Ty) : Option Ty := do
  guard (isCounterTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  (← findStruct prog entry).fields.lookup "key"

/-- Whether the values that `elements` gives fit the types `ts` in order: each
has that type, or becomes a value of it as an argument does. A tuple must have
it by itself: its elements do not convert. -/
def TyEnv.fitAll (prog : Program) (env : TyEnv) (ts : List Ty) (elements : List Ty → List (Expr × Option Ty)) : Bool :=
  let own := if ts.any isTupleTy then elements [] else []
  (ts.zip own).all (fun (t, r) => !isTupleTy t || materialized r.1 r.2 == some t) &&
  (ts.zip (elements ts)).all fun (t, e, u) =>
    u == some t || (argConversions (env.resArg prog e u) ⟨.owned, "x", t⟩).isSome

/-- The dictionary literal with the `n` keys and `n` values that `elements`
gives, inferred where the types it takes are expected of them, where the
type `exp` is expected of the literal; a type parameter expects none. One that does not fit them leaves the
literal with no type. -/
def dictLiteral (prog : Program) (env : TyEnv) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let types : Option (Ty × Ty) := (dictTypes? prog exp).orElse fun _ => do
    guard (exp == .unknown || isArchetype prog (typeName exp))
    let es := elements []
    let own (r : Expr × Option Ty) := (materialized r.1 r.2).filter (· != Ty.unknown)
    pure (← es[0]?.bind own, ← es[n]?.bind own)
  let expected := fun (k, v) => List.replicate n k ++ List.replicate n v
  match types.filter fun ts => keyTy prog ts.1 && copyingOf prog ts.1 != .none && copyingOf prog ts.2 != .none && env.fitAll prog (expected ts) elements with
  | some (k, v) =>
    let t := Ty.struct (appliedName "Dict" [Print.tyText k, Print.tyText v])
    let es := (elements (expected (k, v))).map fun r => eagerValue prog r.1
    (.call (methodCallee (typeName t) literalMethod) [.list (.list k) (es.take n), .list (.list v) (es.drop n)],
      some t)
  | none => (.call dictCall ((elements []).map Prod.fst), none)

/-- The callee that stands for a dictionary of a known type: its first argument is an
empty one of that type, and the others are the keys and then the values. -/
def dictOfCall : Name := "$dictOf"

/-- The type of the elements of the sets of the type `t`, if the program
declares it. -/
def setType? (prog : Program) (t : Ty) : Option Ty := do
  let .struct s := t | none
  guard (genericOf? s == some "Set")
  let .list u ← (findStruct prog s).bind (·.fields.lookup entriesField) | none
  pure u

/-- The set of the type `t` that holds the elements `es` of the type `u`,
which must be copied. -/
def setValue (prog : Program) (t : Ty) (u : Ty) (es : List (Expr × Option Ty)) : Expr × Option Ty :=
  if es.isEmpty then (.call (typeName t) [], some t) else
  if copyingOf prog u == .none then (.call setCall (es.map Prod.fst), none) else
  (.call (methodCallee (appliedName "SetLiteral" [Print.tyText (.array u es.length)]) "$of")
    (es.map (borrowedTransfer ·.1)), some t)

/-- The set that the type `t`, of elements of the type `u`, makes of the `n`
arguments that `elements` gives: of one list, a set of its elements, and
otherwise of the arguments themselves. -/
def setCreation (prog : Program) (t u : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let ofList := n == 1 && ((elements []).head?.bind (·.2)).any fun
    | .list v | .array v _ => v == u || v == .int
    | _ => false
  if ofList then (.call (methodCallee (typeName t) "$from") ((elements [.list u]).map (borrowedTransfer ·.1)), some t)
  else setValue prog t u (elements (List.replicate n u))

/-- What the type `t`, if it is one of sets, makes of the `n` arguments that
`elements` gives (`setCreation`). -/
def setOfType? (prog : Program) (t : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) :=
  (setType? prog t).map (setCreation prog t · n elements)

/-- The type of the sets whose elements are `n` of those that `elements`
gives, which take one type together. -/
def setOf? (prog : Program) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) : Option (Ty × Ty) := do
  let (_, some (.array u _)) := literalResult .unknown .unknown fun u => elements (List.replicate n u) | none
  let u := (materialized (.int 0) (some u)).getD u
  guard (keyTy prog u && copyingOf prog u != .none)
  pure (.struct (appliedName "Set" [Print.tyText u]), u)

/-- Whether the elements `es` of a literal mix literals of integers and of
other numbers, with no number among them whose type they could take. -/
def mixedNumbers (es : List (Expr × Option Ty)) : Bool :=
  let ts := es.filterMap fun r => r.2.filter Ty.isNum
  ts.any (some · != ts.head?)

/-- The parameters of the initializer of the struct `t` that the program
declares: none for one without an initializer, whose creation is the error
that the call gives. -/
def initParams? (prog : Program) (t : Ty) : Option (List Param) := do
  let .struct s := t | none
  guard (!isAppliedName s)
  let sd ← findStruct prog s
  if sd.init.isNone && !sd.fieldwiseInit then return []
  pure (← (callSig prog s).toOption).params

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
expected type have none, as an empty list has. Where a list is expected they are an empty one. -/
def setLiteral (prog : Program) (env : TyEnv) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  if let some u := setType? prog exp then
    let es := elements (List.replicate n u)
    if env.fitAll prog (List.replicate n u) elements then setValue prog exp u es
    else (.call setCall (es.map Prod.fst), none)
  else if exp.isNum && n == 1 then (elements [exp]).headD (.call setCall [], none)
  else if let some r := openCreation? prog exp n elements then r
  else if let some sig := initParams? prog exp then (.call (typeName exp) ((elements (sig.map (·.ty))).map Prod.fst), some exp)
  else if n == 0 then
    if exp matches .list _ then (.list exp [], some exp) else if (dictTypes? prog exp).isSome then (.call (typeName exp) [], some exp) else (.list .unknown [], none)
  else if exp != .unknown then (.call setCall ((elements []).map Prod.fst), none)
  else
    let es := (mergedElems (elements (List.replicate n .unknown))).map unsettledElement
    if es.any (namesSeveral ·.1) then (.list .unknown (es.map Prod.fst), none) else
    let own := (elements []).map fun r => materialized r.1 r.2
    let mixedTuples := (own.head?.join.any isTupleTy) && own.any (some · != own.head?)
    if mixedNumbers es || mixedTuples then (.list .unknown (es.map Prod.fst), none) else
    match setOf? prog n elements with
    | some (t, u) => setValue prog t u (elements (List.replicate n u))
    | none => (.call setCall ((elements []).map Prod.fst), none)

/-- `a in b` on the operands that `elements` gives: the method
`__contains__` of a struct, a search among the elements of a list, an array, a
view or a tuple, or for a text in another. A number holds itself alone. The
elements must be comparable, which the comparison of `b` with itself
tests. One of pointers calls the method of the list or the array. -/
def containsCall (prog : Program) (elements : List Ty → List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let [a, b] := elements [] | none
  if let some (s, fd) := declaredMethod prog b.2 "__contains__" then
    let expected := ((fd.params[1]?).map (·.ty)).getD .unknown
    let a := if isTupleTy expected then a else (elements [expected]).headD a
    return (.call (methodCallee s "__contains__" true) [borrowedTransfer a.1, borrowedTransfer b.1], some fd.result)
  let textIn (a b : Expr × Option Ty) : Expr × Option Ty :=
    (.call "$textIn" [borrowedTransfer (ownText a).1, borrowedTransfer (ownText b).1], some .bool)
  let search (row t : Ty) : Option (Expr × Option Ty) :=
    if !equatable prog t then some (.binary .eq b.1 b.1, some .bool) else do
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
    guard (isTupleTy t)
    let u ← materialized a.1 a.2
    let [a, b] := elements [u, t] | none
    pure (.call (methodCallee (appliedName "Contains" [typeName t, Print.tyText u]) "$of")
      [borrowedTransfer a.1, borrowedTransfer b.1], some .bool)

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
  else if f == namedBraces || f == askedBraces then some (bracesWithNames exp (f == askedBraces) ((elements []).map (·.1)))
  else if f == dictCall then some (dictLiteral prog env exp (n / 2) elements)
  else if f == dictOfCall then
    let t := ((elements []).head?.bind (·.2)).getD exp
    some (dictLiteral prog env t (n / 2) fun ts => (elements (.unknown :: ts)).tail)
  else if f == setCall then some (setLiteral prog env exp n elements)
  else if f == inCall then containsCall prog elements
  else if f == notInCall then (containsCall prog elements).map fun (e, t) => (.unary .not e, t)
  else if f == setTypeCall then
    let es := elements []
    match n, es.head?.bind (·.2) with
    | 1, some (.list u) => some (setCreation prog (.struct (appliedName "Set" [Print.tyText u])) u n elements)
    | 1, some (.array u _) =>
      let u := (materialized (.int 0) (some u)).getD u
      some (setCreation prog (.struct (appliedName "Set" [Print.tyText u])) u n elements)
    | _, some u =>
      -- A set takes its elements out of a list, and an iterator is no element.
      if n == 1 && ((rangeType? u).isSome || isIteratorTy u) then some (.call (noMatchName "Set") (es.map Prod.fst), none)
      else (setOf? prog n elements).map fun (t, u) => setCreation prog t u n elements
    | _, _ => (setOf? prog n elements).map fun (t, u) => setCreation prog t u n elements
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
  else if (variantTypes? prog t).isSome then
    match typed [] with
    -- A variant is a value too, which another of its type cannot hold.
    | [r] => some <| if r.2 == some t then (otherType t, r.2) else
      -- The type of a value is not known before the library declares its function.
      if r.2.isNone then (.list t [r.1], some t) else
      let r := match r with
        | (.list .unknown es, some u) => (.list ((materialized r.1 r.2).getD u) es, materialized r.1 r.2)
        | r => r
      (converted? prog t r).getD (otherType t, some t)
    | rs => some (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map (borrowedTransfer ·.1)), some t)
  else setOfType? prog t n typed <|> (libraryInit prog t).map fun ps => (.call (typeName t) (passed ps), some t)

end MojoGrimoire.Parse
