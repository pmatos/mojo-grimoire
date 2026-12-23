import MojoGrimoire.Comptime.Reached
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

/-- The initializer of the struct `x`, with the fields `fields`, that takes a
value for each of them. No code of the program calls it. -/
def madeInit (x : Name) (fields : List (Name × Ty)) : FunDecl :=
  { name := "__init__", result := .noneType
    params := ⟨.out, "self", .struct x⟩ :: ⟨.read, "$made", .struct madeMark⟩ ::
      fields.map fun (f, t) => ⟨.owned, "$" ++ f, t⟩
    body := if fields.isEmpty then [.pass] else
      fields.map fun (f, _) => .assign (.field (.var "self") f) (.transfer (.var ("$" ++ f))) }

/-- Whether destroying a value of the type `t` runs a destructor that the
program `p` declares, its fields `n` structs deep. -/
def runsDestructor (p : Program) : Nat → Ty → Bool
  | 0, _ => true
  | n + 1, .struct s => (findStruct p s).any fun sd => sd.deinit.isSome || sd.fields.any (runsDestructor p n ·.2)
  | n + 1, .list t | n + 1, .array t _ => runsDestructor p n t
  | _, _ => false

/-- Gives a value of the struct `x` of the program with these fields. It runs
no initializer that the program declares: a struct with one gets another for
this (`madeInit`), and so does one whose values have a destructor to run, since
a call then tells a constant from another value (`madeConstant`). -/
def makeStruct (x : Name) (fields : List (Name × Expr)) : M Expr := do
  let out := (← get).out
  let i := out.structs.findIdx (·.name == x)
  let some sd := out.structs[i]? | outside "a struct that is not there"
  if sd.fieldwiseInit && sd.init.isNone && !runsDestructor out 100 (.struct x) then return .call x (fields.map (·.2))
  let args := .call madeMark [] :: fields.map (·.2)
  let has := (sd.replacedInits ++ sd.init.toList).any isMadeInit
  unless has do
    unless out.structs.any (·.name == madeMark) do
      let mark : StructDecl :=
        { name := madeMark, fields := [], copying := .implicit, fieldwiseInit := true, init := none
          deinit := none, methods := [], conformances := ["ImplicitlyCopyable"] }
      modify fun st => { st with out := { st.out with structs := st.out.structs ++ [mark] } }
    let made := madeInit x sd.fields
    let before := sd.earlierInits.length
    let sd := { sd with implicitInits := sd.implicitInits.map fun k => if k ≥ before then k + 1 else k }
    -- The numbers of the tasks and of the implicit initializers count the
    -- ones before: the new one stands after them all.
    setStruct i <| match sd.init with
      | none => { sd with init := some made }
      | some _ =>
        let (inits, others) := sd.replacedInits.partition (·.name == "__init__")
        { sd with replacedInits := inits ++ others ++ [made] }
    if sd.init.isSome then
      modify fun st =>
        let key (key : Name) := if key.startsWith (x ++ ".") then countedKey st.out key else key
        { st with out := { st.out with
          defaults := st.out.defaults.map fun (k, ds) => (key k, ds)
          markers := st.out.markers.map fun (k, m) => (key k, m) } }
  pure (.call x args)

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
  match typeWhere st.out (declScope sc.within.name) id t e with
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
  if t == staticString then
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
  pure (.value e (settledTy u))

/-- The value that a use of the function `g` of the program is. -/
def functionValue (r : Reader) (g : Name) : M Meaning := do
  requestPlain r g
  pure (.value (.place (.var g)) .unknown)

/-- What the declaration `m` is with the arguments `args` in brackets. -/
def applied (r : Reader) (sc : Scope) (m : Meaning) (args : List BracketArg) : M Meaning := do
  match m, args with
  | .question t k, [(none, e)] | .question t k, [(some "name", e)] =>
    if k == "FieldAt" then return .handle (← fieldTypeAt r sc t e)
    if k == "Field" || k == "field" then return .handle (← fieldTypeNamed sc t (← constantText r sc e))
  | .fieldTypes t, [(none, e)] => return .type (← fieldTypeAt r sc t e)
  | _, _ => pure ()
  let .family g := m | reject sc (.arityMismatch "" 0 args.length)
  if g == reflectWord then
    let [(_, e)] := args | reject sc (.arityMismatch g 1 args.length)
    if let .place (.var x) := e then
      if (nameParts x).isNone && (← r.known sc (.var x)).isNone && (← typeOrTraits? r sc e).isNone then
        reject sc (.unknownVariable x)
    let given := (argumentFor r sc sc { name := "T", bounds := ["AnyType"] } e).run (← get)
    match ← (match given with
      | .error (.rejected ⟨_, .invalidType t⟩) => reject sc (.typeMismatch (.struct "AnyType") t)
      | .error e => throw e
      | .ok (m, st) => do set st; pure m) with
    | .type t => return .handle t
    | _ => reject sc (.typeMismatch (.struct "AnyType") .unknown)
  if let some (a, k, c) ← askedFamily? g then
    let self := [("Self", Meaning.type (.struct a))]
    let params ← bindParams r sc g c.sig self args
    let key ← instanceKey g params
    if let some ks := memberBounds (← get).source c then
      if let some x := (← get).instances.lookup key then return .type (.struct x)
      let sd ← declareBounded a s!"{k}{(← get).instances.length}" ks
      modify fun st => { st with instances := (key, sd.name) :: st.instances }
      return .type (.struct sd.name)
    let t ← r.ty { sc with names := params ++ self } c.ty
    return .value (← symbolFor (unknownNorm t key) t) t
  let p := (← get).source
  if p.structs.any (·.name == g) then
    let params ← bindParams r sc g ((signature? p g).getD {}) [] args
    return .type (.struct (← reachStruct r sc g params))
  match p.constants.find? fun c => c.owner.elim c.name (· ++ "." ++ c.name) == g with
  | some c =>
    let some e := c.value | outside "a constant with no value"
    let params ← bindParams r sc g c.sig [] args
    force r sc (.later (← instanceKey g params) c.ty e params (declScope g) id)
  | none =>
    let one (c : Nat × FunDecl × CtSig) : M Meaning := do
      let x ← requestFun r c.1 (← bindParams r sc g c.2.2 [] args)
      pure (.value (.place (.var x)) .unknown)
    firstOf (reject sc (.unknownVariable g)) one (← candidates g)

/-- What the name `x` with no brackets is, if that is known at compile time,
where `sc` holds the names in scope. A constant is not computed. -/
def headOf (r : Reader) (sc : Scope) (x : Name) : M (Option Meaning) := do
  if let some m := sc.names.lookup x then return some m
  if isTypeOf x then return some (← typeOfMeaning r sc x)
  if let some m ← constantOf none "" [] x then return some m
  let p := (← get).source
  if let some sd := p.structs.find? (·.name == x) then
    if sd.trait then return some (.traits [x])
    if (signature? p x).any (!·.params.isEmpty) then return some (.family x)
    return some (.type (.struct (← reachStruct r sc x [])))
  let cs ← candidates x
  if cs.isEmpty then
    return if x == reflectWord || (p.imported.contains x && x == "Reflected") then some (.family reflectWord) else none
  if cs.any fun (_, _, sig) => sig == {} then return some (← functionValue r x)
  return some (.family x)

/-- What the member `k` of `m` is, if that is known at compile time. -/
def memberMeaning (r : Reader) (sc : Scope) (m : Meaning) (k : Name) : M (Option Meaning) := do
  match m with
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
    | some m, _ => some <$> force r sc m
    | none, .array _ n =>
      if k == "length" then return some (.value ((← get).sizeValue n) .int)
      pure none
    | none, _ => if isLiteralType t then reject sc (.unknownAttribute (Print.tyText t) k) else pure none
  | .value e t =>
    if let some m ← memberOf t k then return some (← force r sc m)
    let out := (← get).out
    if let some (e, u) := shownField? out e t k then return some (.value e u)
    let isField : Bool := match t with
      | .struct x => (findStruct out x).any fun sd => sd.fields.any (·.1 == k)
      | _ => false
    if isField then some <$> valueOf r sc .unknown (.place (.field (.deref "$ref0" e) k)) else pure none
  | _ => pure none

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
      let start ← headOf r sc h
      let first ← match start, parts with
        | none, .brackets args :: rest => match h, args with
          | "Array", [(_, t), (_, n)] => do
            let .type t ← r.meaning sc .unknown t | reject sc (.typeMismatch (.struct "AnyType") .int)
            match ← r.meaning { sc with static := true } .int n with
            | .value e _ => match (plainNorm e).int? with
              | some k => pure (some (Meaning.type (.array t k.toNat), rest))
              | none => pure (some (Meaning.type (.array t (← sizeOf e)), rest))
            | _ => reject sc (.typeMismatch .int .unknown)
          | _, _ => pure none
        | none, _ => pure none
        | some m, rest => pure (some (← force r sc m, rest))
      -- A type may name a member of the type of a variable.
      let first ← match first with
        | some (.dynamic, rest@(.member _ :: _)) => match ← typeOf sc (.place (.var h)) with
          | some t => if isArchetype (← get).out (Print.tyText t) then pure first else pure (some (.type t, rest))
          | none => pure first
        | _ => pure first
      let some (m, rest) := first | pure none
      rest.foldlM (init := some m) fun m s => match m, s with
        | some m, .brackets args => some <$> applied r sc m args
        | some m, .member k => do
          match ← memberMeaning r sc m k with
          | some m => pure (some m)
          | none =>
            -- A call that needs a member of the type it was given finds that a
            -- trait asks for one that is not there.
            if let some (.type (.struct x)) := if h == "Self" then none else sc.names.lookup h then
              let source := (← get).source
              let asks := ((← sourceStruct? x).elim [] (conformedTraits source)).find? fun tr =>
                source.constants.any fun c => c.owner == some tr.name && c.name == k
              if let some tr := asks then throw (.rejected ⟨x, .traitConformance x tr.name⟩)
            reject sc (.unknownAttribute h k)
        | some (.question t "field_types"), .called => pure (some (.fieldTypes t))
        | some _, .called => outside "a call in a type"
        | none, _ => pure none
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
    | some .dynamic | none =>
      if !(← isMemberName k) then pure none else
      match ← typeOf sc (.place (← r.place { sc with static := false } q)) with
      | some t => memberMeaning r sc (.type t) k
      | none => pure none
    | some m => memberMeaning r sc m k
  | .index (.var g) i => match ← headOf r sc g with
    | some m => match ← force r sc m with
      | m@(.family _) | m@(.fieldTypes _) => some <$> applied r sc m (indexArgs i)
      | _ => pure none
    | none => pure none
  | .index q i => match ← r.known sc q with
    | some m@(.question ..) | some m@(.fieldTypes _) | some m@(.family _) => some <$> applied r sc m (indexArgs i)
    | _ => pure none
  | _ => pure none

/-- One step of finding what an expression is at compile time, where the type
`t` is expected of it. -/
def meaningStep (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let sc := { sc with static := true }
  -- `None` is a value where one is expected.
  if t == .unknown || e != .place (.var "None") then
    if let some m ← typeOrTraits? r sc e then return m
  if let some m ← fieldTypes? r sc e then return m
  if e matches .binary .bitAnd .. then
    if let some ks := traitsIn (← get).source 100 e then return .traits ks
  match e with
  | .call "$asked" [.str a, .str k] => return .value (← symbolFor (unknownNorm t s!"{a}.{k}") t) t
  | .call "$asked" [.str a, .str k, e] => return ← askedValue a k (← r.meaning sc .unknown e)
  | .call "$if" [c, a, b] =>
    if let some ma ← typeOrTraits? r sc a then
      let .value c _ ← r.meaning sc .bool c | reject sc (.typeMismatch .bool .unknown)
      return ← if c == .bool true || c == .call "Bool" [.bool true] then pure ma else r.meaning sc t b
  | .method p "__getitem__" [] =>
    -- `P[]` gives no argument, and is no element of a value.
    if let some m@(.family _) ← r.known sc p then return ← applied r sc m []
  | .binary op a b =>
    if op == .bitAnd then
      if let some (.traits ks) ← typeOrTraits? r sc a then
        if let .traits ls ← r.meaning sc .unknown b then return .traits (ks ++ ls)
  | .place p => match ← r.known sc p with
    | some m@(.value _ u) => if t == .unknown || t == u then return m
    | some m@(.family _) | some m@(.handle _) | some m@(.question ..) | some m@(.fieldTypes _) => return m
    | some .dynamic => reject sc (dynamicError (placeRoot p))
    | _ => match p with
      | .var x => if preludeTraits.contains x then return .traits [x]
      | _ => pure ()
  | _ => pure ()
  valueOf r sc t (← r.expr sc e)

/-- One step of the reading of a type. -/
def tyStep (r : Reader) (sc : Scope) (t : Ty) : M Ty := do
  match t with
  | .struct s =>
    if s.startsWith "$" then return t
    match ← r.known sc (.var s) with
    | some (.type t) => pure t
    | some (.family _) => if sc.open_ then pure .unknown else reject sc (.invalidType t)
    | some (.value ..) => reject sc (.valueAsType s)
    | _ => pure t
  | .list u => .list <$> ordinaryType <$> r.ty sc u
  | .array u n => (.array · n) <$> ordinaryType <$> r.ty sc u
  | .listIter u k => (.listIter · k) <$> r.ty sc u
  | .fn ps u raises => do
    let ps ← ps.toList.mapM fun (x, c, t) => do pure (x, c, ordinaryType (← r.ty sc t))
    pure (.fn (.ofList ps) (← r.ty sc u) raises)
  | t => pure t

end MojoGrimoire.Comptime
