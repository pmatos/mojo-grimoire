import MojoGrimoire.Comptime.Calls
import MojoGrimoire.Comptime.TypeOf

/-!
What an expression of compile-time code is: a value, a type, a combination of
traits, or a declaration that still needs arguments in brackets.

A name with brackets and members, `P[3].T`, is read from its left. A field of
a constant is a constant too, and takes no value of the whole
(`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The field `k` of the value `e` of the type `t`, when `e` shows it. -/
def shownField? (prog : Program) (e : Expr) (t : Ty) (k : Name) : Option (Expr × Ty) := do
  let .struct x := t | none
  let .call f args := e | none
  guard (f == x)
  let sd ← findStruct prog x
  let args := match args with
    | .call m [] :: rest => if m == madeMark then rest else args
    | args => args
  guard (args.length == sd.fields.length)
  let i ← sd.fields.findIdx? (·.1 == k)
  pure (← args[i]?, (← sd.fields[i]?).2)

/-- The value of the expression `e` in the pass that checks every declaration,
which computes nothing: what its normal form tells of it. A statement of the
program checks the expression where it stands. -/
def unknownValue (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let st ← get
  let checks (t : Ty) : Stmt := if t == .unknown then .discard e else .decl s!"check__v{st.fresh}" t (some e)
  if let .call f [] := e then
    if let some _ := st.table f then
      if let some fd := findFun st.out f then
        if t == .unknown || t == fd.result then return .value e fd.result
  addExtra (checks t)
  modify fun st => { st with fresh := st.fresh + 1 }
  if markIn? [e] |>.isSome then return .value (.call (← marked .failedEvaluation) []) t
  match ← typeWhere st.out (declScope sc.within.name) id t e with
  | none => pure (.value (.call (← marked .failedEvaluation) []) t)
  | some (u, _) =>
    let u := settledTy u
    let n := match norm st.table false e, u with
      | .other k, .num (.int j) => .atom j k
      | n@(.int ..), .num _ | n@(.bool _), .bool | n@(.bool _), .num .bool => n
      | n, _ => .other n.key
    pure (.value (← symbolFor n u) u)

/-- The value of the expression `e`, which names nothing of compile-time code
any more, where the type `t` is expected. The bodies that it may run are read
first. -/
def valueOf (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  -- No literal converts to a type of another kind.
  let mismatch : Option Ty := match plainNorm e, e, t with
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
      reject sc (.typeMismatch t .string)
  if (← get).checking then return ← unknownValue sc t e
  drainFor r e 1000000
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
  if let some m ← constantOf none "" [] x then return some m
  let p := (← get).source
  if let some sd := p.structs.find? (·.name == x) then
    if sd.trait then return some (.traits [x])
    if (signature? p x).any (!·.params.isEmpty) then return some (.family x [] [])
    return some (.type (.struct (← reachStruct r sc x [])))
  let cs ← candidates x
  if cs.isEmpty then
    return if x == reflectWord || (p.imported.contains x && x == "Reflected") then some (.family reflectWord [] []) else none
  let open_ := applied && cs.any fun (_, _, sig) => sig != {}
  if !open_ && cs.any fun (_, _, sig) => sig == {} then return some (← functionValue r x)
  return some (.family x [] [])

/-- The declaration of the member `k` of the type `t`, whatever the arguments of
the type are. -/
def memberKey (t : Ty) (k : Name) : M Name := do
  let s := match t with
    | .struct i => i
    | t => Print.tyText t
  pure s!"{(((← get).structs.lookup s).map (·.1)).getD s}.{k}"

/-- What the member `k` of `m` is, if that is known at compile time. -/
def memberMeaning (r : Reader) (sc : Scope) (m : Meaning) (k : Name) : M (Option Meaning) := do
  let t : Ty := match m with
    | .type t | .value _ t => t
    | _ => .unknown
  if m matches .type _ && t == dtypeTy then
    if (← sourceStruct? "DType").all isLibraryDType then return some (.value (← dtypeMember sc k) t)
  if let some m ← laneMember? t k then return some m
  if m matches .type _ then
    if let some m := libraryMember? (← get) t k then return some m
  match m with
  | .types x .. => match k, ← packSize? m with
    | "length", some n => pure (some (.value n .int))
    | _, _ => reject sc (.unknownAttribute x k)
  | .pack p .. => reject sc (.unknownAttribute (bareName p.name) k)
  | .handle t =>
    if k == "T" then return some (.type t)
    let known := ["name", "base_name", "is_struct", "field_count", "field_names", "field_types", "field_index",
      "field_offset", "field_ref", "Field", "field", "FieldAt"]
    if known.contains k then return some (.question t k)
    reject sc (.unknownAttribute "Reflected" k)
  | .fieldTypes t =>
    if k == "length" then return some (.value (← fieldCount sc t) .int)
    reject sc (.unknownAttribute "TypeList" k)
  | .type t => match ← memberOf t k, t with
    | some m, _ => some <$> forceOf r sc (← memberKey t k) m (← isGiven sc t)
    | none, .array _ n =>
      if k == "length" then return some (.value ((← get).sizeValue n) .int)
      pure none
    | none, _ => if isLiteralType t then reject sc (.unknownAttribute (Print.tyText t) k) else pure none
  | .value e t =>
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

/-- Whether the type named `s` applies a generic type of the library to
numbers and to types that the program that is made has. -/
def appliesKnown (st : State) (s : Name) : Bool :=
  (genericIn? (.struct s)).any fun g =>
    let ts := writtenArguments g (.struct s)
    !ts.isEmpty && ts.all fun t => (typeNumber? t).isSome || (Ty.structNames t).all fun x => (findStruct st.out x).isSome

/-- The type of the place `p`, whose members may be known at compile time. That of
an argument of the declaration around `sc` may name parameters. -/
def placeTy (r : Reader) (sc : Scope) (p : Place) : M (Option Ty) := do
  -- A type of the library whose arguments are not read yet is `$indexType`.
  let isRead (t : Ty) (st : State) : Bool := t != hiddenTy "$indexType" && (Ty.structNames t).all fun s =>
    (findStruct st.out s).isSome || match nameParts s with
      | none => !isOpened s && !isTypeOf s
      | some (h, _) => (parametersOf st.source h).params.isEmpty || s.startsWith "SIMD[DType." || appliesKnown st s
  if let some t ← typeOf sc (.place (← r.place { sc with static := false } p)) then
    if isRead t (← get) then return some t
  let .var x := p | return none
  (sc.within.params.find? (·.name == x)).mapM fun a => r.ty { sc with static := true } a.ty

/-- The list of the types of the fields that the call `e` gives, if it is
`reflect[T].field_types()`. -/
def fieldTypes? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let .method p "field_types" [] := e | pure none
  match ← r.known sc p with
  | some (.handle t) => pure (some (.fieldTypes t))
  | _ => pure none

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
          match h, args with
          | "Array", [(_, t), (_, n)] => do
            let .type t ← r.meaning sc .unknown t | notType sc t
            match ← r.meaning { sc with static := true } .int n with
            | .value e _ => match (plainNorm e).int? with
              | some k => pure (some (Meaning.type (.array t k.toNat), rest))
              | none =>
                if ← isCheck e then addExtra (.expr e)
                pure (some (Meaning.type (.array t (← sizeOf e)), rest))
            | _ => reject sc (.typeMismatch .int .unknown)
          | "StaticTuple", [(_, t), (_, n)] => do
            let .type t ← r.meaning sc .unknown t | notType sc t
            let .value e _ ← r.meaning { sc with static := true } .int n | reject sc (.typeMismatch .int .unknown)
            let k ← match (plainNorm e).int? with
              | some k => pure k.toNat
              | none => sizeOf e
            pure (some (Meaning.type (appliedTy h [t, literalTy k]), rest))
          | "IndexList", [(_, n)] | "BitSet", [(_, n)] => do
            let .value e _ ← r.meaning { sc with static := true } .int n | reject sc (.typeMismatch .int .unknown)
            let k ← match (plainNorm e).int? with
              | some k => pure k.toNat
              | none => sizeOf e
            pure (some (Meaning.type (appliedTy h [literalTy k]), rest))
          | "SIMD", args | "Scalar", args =>
            if (VectorTy.ofName? x).isSome then pure none else
            pure (some (Meaning.type (← vectorApplied r sc h args), rest))
          | _, _ => pure none
        | none, _ => pure none
        | some .dynamic, .member k :: rest => do
          let some t ← placeTy r sc (.var h) | pure none
          pure ((← memberMeaning r sc (.type t) k).map (·, rest))
        | some m, rest => pure (some (← force r sc m, rest))
      let some (m, rest) := first
        | match parts, ← placeTy r sc (.var h) with
          -- What the type of an argument gives, in the types that come after it.
          | [.member k], some t => do
            let m ← memberMeaning r sc (.type t) k
            if m.isNone && (genericIn? t).isSome then reject sc (.unknownAttribute h k)
            pure m
          | _, _ => pure none
      rest.foldlM (init := some m) fun m s => match m, s with
        | some m, .brackets args => some <$> applied r sc m args
        | some m, .member k => do
          match ← memberMeaning r sc m k with
          | some m => pure (some m)
          | none => reject sc (.unknownAttribute h k)
        | some (.question t "field_types"), .called => pure (some (.fieldTypes t))
        | some _, .called => outside "a call in a type"
        | none, _ => pure none
  | .deref _ (.method q "__getitem__" []) => match ← r.known sc q with
    | some m@(.family ..) => some <$> applied r sc m []
    | _ => pure none
  | .deref _ e => fieldTypes? r sc e
  | .field q k =>
    -- `reflect[T].Field[name="x"]` is one text after the point.
    if let some (k, args) := bracketed? (.var k) then
      match ← r.known sc q with
      | some m@(.handle _) =>
        let some m ← memberMeaning r sc m k | return none
        return some (← applied r sc m args)
      | _ => pure ()
    match ← r.known sc q with
    | some .dynamic | some (.held _) | none =>
      if !(openLibrary.any (·.2.any (·.1 == k)) || (← isMemberName k)) then pure none else
      match ← placeTy r sc q with
      | some t => memberMeaning r sc (.type t) k
      | none => pure none
    | some m => do
      let found ← memberMeaning r sc m k
      if found.isNone && m matches .family .. then
        if !(← get).source.structs.any fun sd => sd.methods.any (·.name == k) then reject sc (.unknownAttribute (placeRoot q) k)
      pure found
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
    | _ => pure none
  | _ => pure none

/-- One step of finding what an expression is at compile time, where the type
`t` is expected of it. A wrong constant has no value, whatever is expected. -/
def meaningStep (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let sc := { sc with static := true }
  let e := match e with
    -- The type of an expression stays one, until inference finds it.
    | .call "$type" [.list (.struct s) []] => if s.startsWith "type_of(" then e else .place (.var s)
    | e => e
  if t == lengthTy then
    let .value e _ ← r.meaning sc .int e | reject sc (.typeMismatch t .unknown)
    return .value e t
  if t == .int || t == .unknown then
    if let some e' ← lengthIn? r sc e then
      let .value e' _ ← valueOf r sc .int e' | reject sc (.typeMismatch .int .unknown)
      return .value e' (if t == .unknown then lengthTy else t)
  if t == .unknown || t == dtypeTy then
    if let some e ← dtypeOf? r sc e then return .value e dtypeTy
  if let .call f [.str k] := e then
    if f == expectedMember then
      if t == .unknown then outside "a member of the type that is expected"
      if let some m ← memberMeaning r sc (.type t) k then return m
      -- A case of an `enum` is a value, which evaluation gives (#1810).
      if (casesOf? (← get).out t).isNone then reject sc (.unknownAttribute (Print.tyText t) k)
  -- `None` is a value where one is expected.
  if t == .unknown || e != .place (.var "None") then
    if let some m ← typeOrTraits? r sc e then return m
  if let some m ← fieldTypes? r sc e then return m
  let library := (← get).source
  match e with
  | .method q "__getitem__" [] =>
    -- `P[]` gives no argument, and is no element of a value.
    if let some m@(.family ..) ← r.known sc q then return ← applied r sc m []
  | .call "$type" [.list t []] =>
    if let some (g, args) := openApplied? t then return ← applied r sc (.family g [] []) args
  | .call "$if" [c, a, b] =>
    if let some ma ← typeOrTraits? r sc a then
      let .value c _ ← r.meaning sc .bool c | reject sc (.typeMismatch .bool .unknown)
      return ← if c == .bool true || c == .call "Bool" [.bool true] then pure ma else r.meaning sc t b
  | .binary op a b =>
    if op == .bitAnd then
      if let some (.traits ks) ← typeOrTraits? r sc a then
        if let .traits ls ← r.meaning sc .unknown b then return .traits (ks ++ ls)
  | .place p => match ← r.known sc p with
    | some m@(.value v u) =>
      if ← isCheck v then
        let st ← get
        -- An unknown value has nothing to check, and its type may not say how to destroy it.
        let known := (Expr.callNames v).any fun f => (st.table f).isSome
        unless known do addExtra (.expr v)
        return m
      if (markIn? [v]).isSome then return m
      if t == .unknown || t == u then return m
    | some m@(.family ..) | some m@(.handle _) | some m@(.question ..) | some m@(.fieldTypes _) => return m
    | some .dynamic | some (.held _) | some (.pack ..) => reject sc (dynamicError (placeRoot p))
    | _ => match p with
      | .var x =>
        if preludeTraits.contains x then return .traits [x]
        if (← headOf r sc x).isNone && (libraryParams? library x).isSome then return .family x [] []
      | _ => pure ()
  | _ => pure ()
  valueOf r sc t (← r.expr sc e)

/-- The type `t` where it is an argument in brackets itself: one with open
parameters is none there. -/
def elementTy (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  if let .struct s := t then
    if s == "_" || (libraryParams? (← get).source (openedName s)).isSome || !s.startsWith "$" && ((← r.known sc (.var s)) matches some (.family ..)) then
      reject sc (.typeMismatch (.struct "AnyType") t)
  r.ty sc t

/-- One step of the reading of a type. -/
def tyStep (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  match t with
  | .struct s =>
    if s.startsWith "$" then return t
    if isFunctionTrait s then reject sc (.typeMismatch t .unknown)
    -- The origins of a struct are no parameters of the copy (#1822).
    if let (b, o :: os) := heldParts s then
      if let some x := ownCopy? (← get) sc b (o :: os) then return .struct (withOrigins x (o :: os))
      return ← match ← r.ty sc (.struct b) with
        -- A mark of an error (`marked`) is no struct.
        | .struct x => pure (.struct (if x.startsWith "$" then x else withOrigins x (o :: os)))
        | t => pure t
    match ← r.known sc (.var s) with
    | some (.type t) => pure t
    | some (.family ..) => reject sc (.invalidType t)
    | some (.types ..) => reject sc (.valueAsType s)
    | some (.value e _) => .struct <$> markedUse sc e (.valueAsType s)
    | none => if (libraryParams? (← get).source s).isSome then reject sc (.invalidType t) else pure t
    | _ => pure t
  | .list u => .list <$> ordinaryType <$> elementTy r sc u
  | .array u n => (.array · n) <$> ordinaryType <$> elementTy r sc u
  | .listIter u k => (.listIter · k) <$> r.ty sc u
  | .fn ps u effect => do
    let read := if (appliedGeneric? u).isSome then elementTy r sc else r.ty sc
    if let some params := (appliedGeneric? u).bind (openLibrary.lookup ·) then
      if ps.toList.length < params.length then reject sc (.arityMismatch "" params.length ps.toList.length)
    let ps ← ps.toList.mapM fun (x, c, t) => do pure (x, c, ordinaryType (← read t))
    pure (.fn (.ofList ps) (← r.ty sc u) effect)
  | t => pure t

end MojoGrimoire.Comptime
