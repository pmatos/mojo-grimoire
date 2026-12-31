import MojoGrimoire.Comptime.EvaluatedCalls
import MojoGrimoire.Comptime.Calls
import MojoGrimoire.Comptime.Conversions
import MojoGrimoire.Comptime.FunctionTypes
import MojoGrimoire.Comptime.TypeOf
import MojoGrimoire.Comptime.AppliedLibrary
import MojoGrimoire.Comptime.MethodConstants
import MojoGrimoire.Comptime.TypeExpressions
import MojoGrimoire.Comptime.UnknownValues

/-!
What an expression of compile-time code is: a value, a type, a combination of
traits, or a declaration that still needs arguments in brackets.

A name with brackets and members, `P[3].T`, is read from its left. A field of
a constant is a constant too, and takes no value of the whole
(`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value of the expression `e`, which names nothing of compile-time code
any more, where the type `t` is expected. The bodies that it may run are read
first. -/
def valueOf (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  -- No literal converts to a type of another kind.
  let mismatch : Option Ty := match plainNorm e, e, (if isStaticString t then .string else t) with
    | .bool _, _, .num _ | .bool _, _, .string => some .bool
    | .int none _, _, .bool | .int none _, _, .string => some .int
    | _, .str _, .num _ | _, .str _, .bool => some .string
    | _, _, _ => none
  if let some u := mismatch then reject sc (.typeMismatch t u)
  let chosen := e matches .call "$if" _
  let quick : Option (Expr × Ty) := if chosen then none else match plainNorm e, e with
    | .int none p, _ => p.const?.bind fun n => match t with
      | .unknown => some (.int n, .int)
      | .num k => some (typed t (.int n), .num k)
      | _ => none
    | .int (some k) p, _ => p.const?.bind fun n =>
      if t == .unknown || t == .num (.int k) then some (.num (.ofInt (.int k) n), .num (.int k)) else none
    | .float x, _ => if t == .unknown then some (.num (.literal x), .num (.float .float64)) else none
    | .bool b, _ => if t == .unknown || t == .bool then some (.bool b, .bool) else none
    | _, .str _ => if t == .unknown then some (e, .string) else none
    | _, _ => none
  if let some (e, u) := quick then return .value e u
  if isStaticString t then
    match literalText? e with
    | some s =>
      -- A literal of a declared type is not known when it is compared.
      if (← get).checking then return .value (← symbolFor (.other (Print.exprText 0 (.str s))) t) .string
      return .value (.str s) .string
    | none => match e with
      | .call f [] => if ((← get).table f).isSome then return .value e .string
      | _ => pure ()
  -- A call that gives one runs, as that of any function does.
  let t := if isStaticString t then staticText else t
  if (← get).checking then return ← unknownValue sc t e
  drainFor r e 1000000
  settleConversionsOf r t e (drainFor r e 1000000)
  let (e, u) ← evaluate (← get).out makeStruct sc t e
  pure (.value (if u == dtypeTy then namedDType e else e) (settledTy u))

/-- What the name `x` with no brackets is, if that is known at compile time,
where `sc` holds the names in scope. A constant is not computed. Of the functions
of a name, brackets after it, `applied`, mean one that takes them. -/
def headOf (r : Reader) (sc : Scope) (x : Name) (applied : Bool := false) : M (Option Meaning) := do
  if let some m := sc.names.lookup x then
    let .nested g := m | return some m
    return some (← if (← candidates g).any fun (_, _, sig) => sig == {} then functionValue r g else pure (.family g [] []))
  if isTypeOf x then return some (← typeOfMeaning r sc x)
  if isTypeExpression x then return some (← typeExpression r sc x)
  -- A parameter of the struct is `Self.x`, and hides what the file declares as `x`.
  if let some (.type (.struct s)) := sc.names.lookup "Self" then
    if (((← get).structs.lookup (heldStruct s)).bind (·.2.lookup x)).isSome then reject sc (.unknownVariable x)
  if let some m ← constantOf none "" [] x then return some m
  let p := (← get).source
  if let some sd := p.structs.find? (·.name == x) then
    if sd.trait then return some (.traits [x])
    if (signature? p x).any (!·.params.isEmpty) then return some (.family x [] [])
    return some (.type (.struct (← reachStruct r sc x [])))
  let cs ← candidates x
  if cs.isEmpty then
    if x == reflectFunctionWord && p.imported.contains x then return some (.family reflectFunctionWord [] [])
    return if x == reflectWord || (p.imported.contains x && x == "Reflected") then some (.family reflectWord [] []) else none
  let open_ := applied && cs.any fun (_, _, sig) => sig != {}
  if !open_ && cs.any fun (_, _, sig) => sig == {} then return some (← functionValue r x)
  return some (.family x [] [])

/-- What the member `k` of `m` is, if that is known at compile time. -/
def memberMeaning (r : Reader) (sc : Scope) (m : Meaning) (k : Name) : M (Option Meaning) := do
  let t : Ty := match m with
    | .type t | .value _ t => t
    | _ => .unknown
  if m matches .type _ && t == dtypeTy && !isDTypeMethod k then
    if (← sourceStruct? "DType").all isLibraryDType then return some (.value (← dtypeMember sc k) t)
  if let some m ← laneMember? t k then return some m
  if m matches .type _ then
    if let some m := libraryMember? (← get) t k then return some m
    if mayHaveMember t k && !uncomputedMember t k then outside s!"the compile-time member `{k}`"
  match m with
  | .types x .. => match k, ← packSize? m with
    | "length", some n => pure (some (.value n .int))
    | _, _ => reject sc (.unknownAttribute x k)
  | .pack p .. => reject sc (.unknownAttribute (bareName p.name) k)
  | .handle t =>
    if k == "T" then return some (.type t)
    let known := ["name", "base_name", "is_struct", "field_count", "field_names", "field_types", "field_index",
      "field_offset", "field_ref", "annotations", "Field", "field", "FieldAt"]
    let known := if (handledFunction? t).isSome then ["display_name", "linkage_name"] else known
    if known.contains k then return some (.question t k)
    reject sc (.unknownAttribute "Reflected" k)
  | .fieldTypes t =>
    if k == "length" then return some (.value (← fieldCount sc t) .int)
    reject sc (.unknownAttribute "TypeList" k)
  | .type t => do
    if let some x ← repeatedIn? t then reject sc (.duplicate x)
    match ← memberOf t k, t with
    | some m, _ => some <$> forceOf r sc (← memberKey t k) m (← isGiven sc t)
    | none, .array _ n =>
      if k == "length" then return some (.value ((← get).sizeValue n) .int)
      pure none
    | none, _ => if isLiteralType t then reject sc (.unknownAttribute (Print.tyText t) k) else pure none
  | .value e t =>
    noMember sc e k
    if t == dtypeTy && (← sourceStruct? "DType").all isLibraryDType then reject sc (.unknownAttribute "DType" k)
    if let some m ← memberOf t k then return some (← forceOf r sc (← memberKey t k) m)
    let out := (← get).out
    if let some (e, u) := shownField? out e t k then return some (.value e u)
    let isField : Bool := match t with
      | .struct x => (findStruct out x).any fun sd => sd.fields.any (·.1 == k)
      | _ => false
    if isField then some <$> valueOf r sc .unknown (.place (.field (.deref "$ref0" e) k)) else pure none
  | .family .. => openMember r sc m k
  | _ => pure none

/-- What the member `k` of a value of the type `t` is, if it is known at compile
time. A value of a type parameter has none of those that the traits ask for: only
the type has them (`tests/sweep/associated-types/README.md`). -/
def valueMember (r : Reader) (sc : Scope) (t : Ty) (k : Name) : M (Option Meaning) := do
  if let .struct x := t then
    if isArchetype (← get).out x && (← memberOf t k).isSome then reject sc (.unknownAttribute x k)
  if k == "Ts" then if let some ts := tupleParts? (← get).out t then
    return some (.types k ts ((sc.packOf? ts).getD []))
  memberMeaning r sc (.type t) k

/-- One step of finding what a place is at compile time. -/
def knownStep (r : Reader) (sc : Scope) (p : Place) : M (Option Meaning) := do
  match p with
  | .var x => match nameParts x with
    | none => do
      let some m ← headOf r sc x | pure none
      some <$> force r sc m
    | some (h, parts) => do
      let start ← headOf r sc h (parts.head? matches some (.brackets _))
      let first ← match start, parts with
        | none, .brackets args :: rest =>
          if opensLibrary (← get).source h args then pure (some (.family h [] [], parts)) else
          if let some t := appliedLiteral? sc.names h args then pure (some (.type t, rest)) else
          appliedLibrary r sc x h args rest
        | none, .member k :: _ =>
          if (openLibrary.lookup h).isSome && ((← placeTy r sc (.var h)).elim true fun t => (openTypeValue? t).isSome && needsArguments h k) then reject sc (.arityMismatch h 1 0) else pure none
        | none, _ => pure none
        | some .dynamic, .member k :: rest => do
          let some t ← placeTy r sc (.var h) | pure none
          pure ((← valueMember r sc t k).map (·, rest))
        | some m, rest => pure (some (← force r sc m, rest))
      let some (m, rest) := first
        | match parts, ← placeTy r sc (.var h) with
          -- What the type of an argument gives, in the types that come after it.
          | [.member k], some t => do
            let m ← valueMember r sc t k
            if m.isNone && (genericIn? t).isSome then reject sc (.unknownAttribute h k)
            pure m
          | _, _ => pure none
      rest.foldlM (init := some m) fun m s => match m, s with
        | some m, .brackets args => if m.subscripts then pure none else some <$> applied r sc m args
        | some m, .member k => do
          match ← memberMeaning r sc m k with
          | some v => some <$> asPromised r sc h k m v
          | none =>
            if let .type t := m then if collectionMethod t k || uncomputedMember t k then return none
            -- A call that needs a member of its type finds that a
            -- trait asks for one not there.
            if let some (.type (.struct x)) := if h == "Self" then none else sc.names.lookup h then
              let source := (← get).source
              let asks := ((← sourceStruct? x).elim [] (conformedTraits source)).find? fun tr =>
                source.constants.any fun c => c.owner == some tr.name && c.name == k
              if let some tr := asks then throw (.rejected ⟨x, .traitConformance x tr.name⟩)
            reject sc (← lackedType h k m)
        | some (.question t "field_types"), .called => pure (some (.fieldTypes t))
        | some _, .called => outside "a call in a type"
        | none, _ => pure none
  | .deref _ (.method q "__getitem__" []) => match ← r.known sc q with
    | some m@(.family ..) => some <$> applied r sc m []
    | _ => methodApplied? r sc q []
  | .deref _ e => fieldTypes? r sc e
  | .field q k =>
    if let some x := appliedMember? q k then return ← r.known sc (.var x)
    -- `reflect[T].Field[name="x"]` is one text after the point.
    if let some (k, args) := bracketed? (.var k) then
      match ← r.known sc q with
      | some m@(.handle _) =>
        let some m ← memberMeaning r sc m k | return none
        return some (← applied r sc m args)
      | _ => pure ()
    match ← r.known sc q with
    | some .dynamic | some (.held _) | none =>
      if !(k == "Ts" || openLibrary.any (·.2.any (·.1 == k)) || (← isMemberName k)) then pure none else
      match ← placeTy r sc q with
      | some t =>
        -- What locates an array runs first, though its type has the length.
        if k == "length" && t matches .array .. && !sc.static && Parse.foundOnce q then return none
        valueMember r sc t k
      | none => pure none
    | some m => do
      let found ← memberMeaning r sc m k
      if found.isNone && m matches .type _ then return ← methodConstant? r m k
      if found.isNone && m matches .family .. then
        if !(← get).source.structs.any fun sd => sd.methods.any (·.name == k) then reject sc (.unknownAttribute (placeRoot q) k)
      match q with
      | .var x => found.mapM (asPromised r sc x k m)
      | _ => pure found
  | .index (.var g) i => match ← if (nameParts g).isSome then r.known sc (.var g) else headOf r sc g true with
    | some m => match ← force r sc m with
      | m@(.family ..) | m@(.fieldTypes _) | m@(.types ..) => some <$> applied r sc m (indexArgs i)
      | _ => pure none
    | none =>
      if g == "Scalar" then some <$> .type <$> vectorApplied r sc g [(none, i)] else
      if ["Dict", "Optional"].contains g && (libraryParams? (← get).source g).isSome then
        some <$> applied r sc (.family g [] []) [(none, i)]
      else pure none
  | .index q i => match ← r.known sc q with
    | some m@(.family ..) | some m@(.question ..) | some m@(.fieldTypes _) | some m@(.types ..) => some <$> applied r sc m (indexArgs i)
    | _ => methodApplied? r sc q (indexArgs i)
  | _ => pure none

/-- One step of finding what an expression is at compile time, where the type
`t` is expected of it. A wrong constant has no value, whatever is expected. -/
def meaningStep (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let sc := { sc with static := true }
  let st ← get
  let library := st.source
  let e := match e with
    -- The type of an expression stays one until inference finds it, as does a parameter's.
    | .call "$type" [.list (.struct s) []] => if s.startsWith "type_of(" || isArchetype st.out s then e else .place (.var s)
    | e => evaluatedCalls library e
  if t == lengthTy then
    let .value e _ ← r.meaning sc .int e | reject sc (.typeMismatch t .unknown)
    return .value e t
  if let .place (.var x) := e then if t == .bool || t == dtypeTy then
    if let some (.value _ u) := sc.names.lookup x then if u == lengthTy then reject sc (.typeMismatch t u)
  if t == .int || t == .unknown then
    if let some e' ← lengthIn? r sc e then
      let .value e' _ ← valueOf r sc .int e' | reject sc (.typeMismatch .int .unknown)
      return .value e' (if t == .unknown then lengthTy else t)
  if startsExpected e then
    if t == .unknown then reject sc .caseWithoutType
    if t == dtypeTy then if let some e ← dtypeOf? r sc e then return .value e dtypeTy
    -- A case of an `enum` is a value, which evaluation gives (#1810).
    if (casesOf? (← get).out t).isNone then
      return ← r.meaning { sc with names := (expectedMember, .type t) :: sc.names } t (startedBy expectedMember e)
  if t == .unknown || t == dtypeTy then
    if let some e ← dtypeOf? r sc e then return .value e dtypeTy
  -- `None` is a value where one is expected.
  if t == .unknown || e != .place (.var "None") then
    if let some m ← typeOrTraits? r sc e then return m
  if let some m ← fieldTypes? r sc e then return m
  match e with
  | .method q "__getitem__" [] =>
    -- `P[]` gives no argument, and is no element of a value.
    if let some m@(.family ..) ← r.known sc q then return ← applied r sc m []
  | .call "$asked" [.str a, .str k] => return .value (← symbolFor (unknownNorm t s!"{a}.{k}") t) t
  | .call "$asked" [.str a, .str k, e] => return ← askedValue a k (← r.meaning sc .unknown e)
  | .call "$type" [.list t []] =>
    if let some (g, args) := openApplied? t then return ← applied r sc (.family g [] []) args
  | .call "$if" [c, a, b] =>
    if let some ma ← typeOrTraits? r sc a then
      let .value c _ ← r.meaning sc .bool c | reject sc (.typeMismatch .bool .unknown)
      return ← if c == .bool true || c == .call "Bool" [.bool true] then pure ma else r.meaning sc t b
  | .binary op a b =>
    if computes op then
      let source := (← get).source
      let named : Meaning → Option Ty
        | .type u => some (.struct (typeValueName (Print.tyText u)))
        | .traits (k :: _) => some (.struct (typeValueName k))
        | .value _ u => some u
        | _ => none
      let left ← typeOrTraits? r sc a
      if left.isSome || (← typeOrTraits? r sc b).isSome then
        rejectUnknown r sc a
        let m ← r.meaning sc .unknown a
        rejectUnknown r sc b
        let n ← r.meaning sc .unknown b
        if op == .bitAnd then if let (.traits ks, .traits ls) := (m, n) then return .traits (ks ++ ls)
        if let (some t, some u) := (named m, named n) then
          if let .error e := listedOperator source (binaryMethod op) t u then reject sc e
  | .place p => match ← r.known sc p with
    | some m@(.value v u) =>
      if u == .unknown then rejectFunction library sc t v
      if ← isCheck v then
        let st ← get
        -- An unknown value has nothing to check, and its type may not say how to destroy it.
        let known := (Expr.callNames v).any fun f => (st.table f).isSome
        unless known do addExtra (.expr v)
        return m
      if (markIn? [v]).isSome then return m
      if isLiteralType u then reject sc (dynamicError (placeRoot p))
      if t == .unknown || t == u then return m
    | some m@(.family ..) => rejectFunction library sc t e; return m
    | some m@(.handle _) | some m@(.question ..) | some m@(.fieldTypes _) => return m
    | some .dynamic | some (.held _) | some (.pack ..) => reject sc (dynamicError (placeRoot p))
    | _ => match p with
      | .var x =>
        if preludeTraits.contains x then return .traits [x]
        if (← headOf r sc x).isNone && (libraryParams? library x).isSome then return .family x [] []
      | p => rejectOpenMethod r sc p
  | _ => pure ()
  let (sc, e) ← constantMembers r sc t e
  valueOf r sc t (← r.expr sc e)

/-- One step of the reading of a type. -/
def tyStep (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  match t with
  | .struct s =>
    if s.startsWith "$" then return t
    if let some u := traitType? s then refuseTrait r sc t u
    -- The origins of a struct are no parameters of the copy (#1822).
    if let (b, o :: os) := heldParts s then
      if let some x := ownCopy? (← get) sc b (o :: os) then return .struct (withOrigins x (o :: os))
      return ← match ← r.ty sc (.struct b) with
        -- A mark of an error (`marked`) is no struct.
        | .struct x => pure (.struct (if x.startsWith "$" then x else withOrigins x (o :: os)))
        | t => pure t
    checkVariables r sc s
    match ← r.known sc (.var s) with
    | some (.type t) => pure t
    | some (.family ..) => reject sc (.invalidType t)
    | some (.types ..) => reject sc (.valueAsType s)
    | some (.value e _) => .struct <$> valueInType sc s e
    | some (.traits (k :: _)) => pure (if isTypeExpression s then .struct k else t)
    | none => unnamedType r sc t s
    | _ => pure t
  | .list u => .list <$> elementType <$> elementTy r sc u
  | .array u n => (.array · n) <$> elementType <$> elementTy r sc u
  | .listIter u k => (.listIter · k) <$> r.ty sc u
  | .fn ps u effect => do
    if let some e := tupleMisfit? t then reject sc e
    if let some x := packedTypes? t then
      if let some (.types _ ts _) ← r.known sc (.var x) then
        if ts.isEmpty && appliedGeneric? u == some "Variant" then reject sc (.violatedConstraint t "Variant")
        return .fn (.ofList (ts.map (none, .read, ·))) u effect
    let read := if (appliedGeneric? u).isSome then elementTy r sc else r.ty sc
    if let some params := (appliedGeneric? u).bind (openLibrary.lookup ·) then
      if ps.toList.length < params.length then reject sc (.arityMismatch "" params.length ps.toList.length)
    if let some g := appliedGeneric? u then checkCount r sc g ps.types
    let raised ← ps.raised.mapM (r.ty sc)
    let ps ← (← withoutPacks r sc ps.toList).mapM fun (x, c, t) => do pure (x, c, elementType (← read t))
    -- A range has no such name.
    if (appliedGeneric? u).isSome && ps.any (rangeType? ·.2.2 |>.isSome) then outside "a range as the argument of a type"
    functionTy r sc raised ps u effect
  | t => pure t

end MojoGrimoire.Comptime
