import MojoGrimoire.Comptime.OwnIndex
import MojoGrimoire.Comptime.ParameterParts
import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.Choice
import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.OpenGetters
import MojoGrimoire.Comptime.Questions
import MojoGrimoire.Comptime.ValueSubscripts

/-!
The expressions of a program with every name of compile-time code replaced by
what it stands for.

A use of a constant makes a value of it where it stands. Only a value of a
type that is copied implicitly is made so: any other needs
`materialize[N]()`, or is used at compile time, `comptime (len(N))`
(`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether a value of the type `t` is made from a constant wherever the
constant is used. -/
def madeImplicitly (prog : Program) : Ty → Bool
  | .list _ | .array .. | .listIter .. => false
  | .struct s => match findStruct prog s with
    | some sd => sd.copying == .implicit
    | none => match writtenTy (.struct s) with
      | .fn ps _ _ => ps.toList.all fun (_, _, t) => !(t matches .list _ | .array ..)
      | _ => true
  | .fn ps r _ => (appliedGeneric? r).isNone || ps.toList.all fun (_, _, t) => match t with
    | .list _ | .array .. => false
    | .struct s => (findStruct prog s).all (·.copying == .implicit)
    | _ => true
  | _ => true

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. A
constant that holds a type or a trait stands for its name. -/
def use (r : Reader) (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  let named (n : Name) : M Expr :=
    if sc.static then erroneous sc (.valueAsType x) else pure (.call (typeValueName n) [])
  match m with
  | .value e t =>
    if t == lengthTy && !sc.static then return ← runningLength r e
    if t == dtypeTy then return ← runningDType r e
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type t => named (Print.tyText t)
  | .traits _ => named x
  | .types .. => erroneous sc (.valueAsType x)
  | .family g .. =>
    let source := (← get).source
    if source.structs.any (·.name == g) && !source.cases.any (·.name == g) then named (openTypeName g) else
      erroneous sc (if source.funs.countP (·.name == g) > 1 then .ambiguousCall g else .arityMismatch g 0 0)
  | .handle _ | .question .. | .fieldTypes _ => erroneous sc (.valueAsType x)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))
  | .pack .. => if sc.static then erroneous sc (dynamicError x) else outside s!"`{x}` as a value, which holds arguments of several types"
  | .held p => if sc.static then erroneous sc (dynamicError x) else pure (.place p)
  | .uncaptured => erroneous sc (.notCaptured x)
  | .nested g => outside s!"the function `{g}`"

/-- Whether the argument `a` of the type `v` cannot be passed as the type `u`:
instances of one generic type that differ, or types of which none converts to
the other. The elements of a literal still convert, but no text to a number. -/
def misfits (st : State) (u v : Ty) (a : Expr) : Bool :=
  -- A value converts to an `Optional` as to what that holds.
  let u := if genericIn? u == some "Optional" && !(genericIn? v == some "Optional") then
      (((valuesOf st "Optional" u).getD []).findSome? fun | (_, .type t) => some t | _ => none).getD u
    else u
  let literal : Bool := match a with
    | .list t _ => t == .unknown
    | .call f _ => f.startsWith "$"
    | _ => false
  let ofProgram (t : Ty) : Bool := match t with
    | .struct s => (st.structs.lookup s).isSome
    | _ => false
  let plain (t : Ty) := t matches .num _ | .bool | .string
  let texts (t t' : Ty) : Bool := match t, t' with
    | .string, .num _ | .num _, .string => true
    | _, _ => false
  match u, v, genericIn? u, genericIn? v with
  | .struct x, .struct y, none, none =>
    x != y && (st.structs.lookup x).any fun a => (st.structs.lookup y).any (·.1 == a.1)
  | u, v, some g, some g' =>
    if literal && g != g' && !(["List", "Array"].contains g' && ["List", "Array", "Deque", "LinkedList"].contains g) then true else
    if !literal then g != g' || Print.tyText (settledTy u) != Print.tyText (settledTy v) else
    let types (t : Ty) := (((genericIn? t).bind (valuesOf st · t)).getD []).filterMap fun | (_, .type t) => some t | _ => none
    ((types u).zip (types v)).any fun (t, t') => texts t t'
  | _, _, some _, none => plain v || ofProgram v
  | u, _, none, some _ => plain u && !literal
  | u, v, none, none => texts u v || plain u && ofProgram v

/-- Rejects an argument whose type leaves parameters open there, when what these
brackets give is not what its own type has: a `P[4, 5]` for a `P[3, _]`. `params`
are the values of the parameters of the function, which takes `ps`, and `filled`
its arguments with their types. -/
def fitsOpened (r : Reader) (sc : Scope) (ps : List Param) (params : List (Name × Meaning)) (filled : List (Ty × Expr)) :
    M Unit := do
  for (t, a) in filled do
    if params.any fun (x, _) => isOpened x && mentions x (Print.tyText t) then
      let u ← r.ty { sc with names := params, static := true, within := { sc.within with params := ps }, wrap := id } t
      let some v ← typeOf sc a | continue
      let st ← get
      if misfits st u v a then reject sc (.typeMismatch u v)

/-- Checks what the types among the values `params` of a call's brackets need: a
type that holds values of a struct, such as `Optional[S]`, needs what `S` holds,
and `S` alone needs nothing (#1597). -/
def bracketChecks (params : List (Name × Meaning)) : M Unit := do
  if !(← get).checking then return
  for (_, m) in params do
    let .type t := m | pure ()
    if t matches .struct _ then continue
    for x in Ty.structNames t do
      let out := (← get).out
      if (findStruct out x).any (!·.archetype) && ["Movable", "Deinitable"].all (conformsTo out (.struct x)) then
        addExtra (.decl s!"check__v{(← get).fresh}" (.list (.struct x)) (some (.list .unknown [])))
        modify fun st => { st with fresh := st.fresh + 1 }

/-- Rejects a call whose brackets name an origin, `f[Pointer[T, o]](p)`, that the
pointer `p` does not have. `params` are the values of the parameters in
brackets, and `filled` the types of the others with their arguments (#1822). -/
def checkGivenOrigins (r : Reader) (sc : Scope) (params : List (Name × Meaning)) (filled : List (Ty × Expr)) :
    M Unit := do
  for (t, e) in filled do
    let t ← r.ty { sc with names := params, static := true } t
    unless holdsPointer t do continue
    let some u ← typeOf sc e | continue
    -- The origin of a view is not in its type, so a declaration compares them.
    if isHeldView t && isView u then
      if (← get).checking then
        addExtra (.decl s!"check__v{(← get).fresh}" t (some e))
        modify fun st => { st with fresh := st.fresh + 1 }
      continue
    -- The type as a declaration there has it, which finds the places it names.
    let some (t, _) ← typeWhere (← get).out sc.within sc.wrap t e | continue
    let t := match t, pointerTy? u with
      | .listIter v (.pointer .inferred o), some (_, k, _) => .listIter v (.pointer k o)
      | t, _ => fillPointer t u
    if t != u && !isView u && !pointerConverts u t then reject sc (.typeMismatch t u)

/-- Calls the function `g` of the program, one of whose declarations has
parameters, with `brackets` in brackets after what
`start` has: the one that fits best, where `call` is
the text of the call (`chosenRival`). -/
def callOpen (r : Reader) (sc : Scope) (g : Name) (start : Start) (call : Name)
    (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let source := (← get).source
  let key (i : Nat) := overloadName g ((source.funs.take i).countP (·.name == g))
  let filled (i : Nat) (fd : FunDecl) := filledBy source (key i) fd.params args
  let bound (i : Nat) (fd : FunDecl) (sig : CtSig) : M (List (Name × Meaning)) := do
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit g fd.params.length args.length why)
    let own : Scope := { names := (← envOf g).names, within := declScope g }
    let params ← bindParams r sc g sig [] brackets (start := start) (ps := fd.params) fun f =>
      inferFrom r sc own given f >>= inferDefaults r (key i) fd.params [] args
    fitsOpened r sc fd.params (params ++ own.names) given
    pure params
  let run (i : Nat) (params : List (Name × Meaning)) : M Expr := do
    let x ← requestFun r i params
    if !brackets.isEmpty then
      bracketChecks params
      unless (paramOrigins params).isEmpty do
        if let some (.ok given) := (source.funs[i]?).map (filled i) then checkGivenOrigins r sc params given
    pure (.call x (args ++ (← hiddenArgs x)))
  if (layoutQuestions.contains g && source.imported.contains g : Bool) then
    -- Neither declaration takes it, so the compiler says which it tried.
    if let some k := brackets.findSome? fun (_, e) => if e matches .call .. then dtypeName? e else none then
      return ← erroneous sc (.unknownAttribute "AnyType" k)
  let cs ← candidates g
  let [(i, fd, sig)] := cs | do
    let rivals := cs.zipIdx.map fun ((i, fd, sig), k) => (({ index := k, key := key i, params := fd.params, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownVariable g)
      bound i fd c.sig
    match ← chosenRival r sc g call (rivals.map (·.1)) [] args bind with
    | .error f => return .call f args
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownVariable g)
      return ← caught (do run i (← bind c)) (erroneous sc)
  caught (do run i (← bound i fd sig)) fun e => do
    -- An argument that does not fit comes before a parameter without a value
    -- and before a claim that does not hold.
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => mentions p.name x
    let places := sig.params.countP (·.kind != .inferred)
    let fits := brackets.length ≤ sig.params.length && brackets.countP (·.1.isNone) ≤ places
    if fits && e matches .arityMismatch .. | .typeMismatch _ .unknown | .violatedConstraint .. | .unprovenConstraint _ | .unexpectedKeyword _ then
      if let .ok taken := filled i fd then
        for (t, a) in taken do
          if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with static := true } t) (some a))
          modify fun st => { st with fresh := st.fresh + 1 }
    erroneous sc e

/-- The method `m` of the struct `x` of the program that a call with `args` and
`brackets` in brackets runs, by its name there, when a declaration of it has
parameters of its own or a `where`; `m` itself when none has. `receiver` is the
value before the point, unless that is a type, and `call` the text of the call
(`chosenRival`): of several that differ in their `where` alone, it runs the one
whose condition holds. An error is marked by the name (`marked`). -/
def methodOpen (r : Reader) (sc : Scope) (x m call : Name) (receiver : Option Expr) (brackets : List BracketArg)
    (args : List Expr) : M Name := do
  let x := heldStruct x
  let some (s, _) := (← get).structs.lookup x | pure m
  let some sd ← instanceDecl? x s | pure m
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let key (i : Nat) := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
  let own (i : Nat) (fd : FunDecl) := if sd.staticAt i then fd.params else fd.params.drop 1
  -- The receiver of `S.m(…)` is an argument like any other.
  let filled (i : Nat) (fd : FunDecl) : Except Misbinding (List (Ty × Expr)) :=
    match filledBy p (key i) (own i fd) args, filledBy p (key i) fd.params args with
    | .error _, .ok given | .ok given, _ => .ok given
    | .error why, _ => .error why
  let bound (i : Nat) (fd : FunDecl) (sig : CtSig) : M (List (Name × Meaning)) := do
    let ps := own i fd
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit m ps.length args.length why)
    let params ← bindParams r sc m sig names brackets (ps := ps) fun f =>
      inferFrom r sc { names, within := declScope s } given f >>= inferDefaults r (key i) ps names args
    fitsOpened r sc fd.params (params ++ names) given
    pure params
  let [(i, fd, sig)] := all | do
    let rivals := throughTrait (← get) receiver m <| all.zipIdx.map fun ((i, fd, sig), k) =>
      (({ index := k, key := key i, params := (withSelf s fd).params, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownAttribute s m)
      bound i fd c.sig
    let receiver := if all.all fun (i, _, _) => sd.staticAt i then none else receiver
    match ← chosenRival r sc m call (rivals.map (·.1)) names (receiver.toList ++ args) bind with
    | .error m => return m
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownAttribute s m)
      return ← if c.sig == {} then pure m else do requestMethod r x i (← bind c)
  caught (do requestMethod r x i (← bound i fd sig)) fun e => do
    -- An argument that does not fit comes before a `where` that does not hold.
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => mentions p.name x
    if let .ok given := if receiver.isSome then filledBy p (key i) (own i fd) args else filled i fd then
      for (t, a) in given do
        if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with names, static := true } t) (some a))
        modify fun st => { st with fresh := st.fresh + 1 }
    marked e

/-- The place that holds the value `e` of a constant while an operation uses
it. -/
def heldPlaceOf (e : Expr) : M Place := do
  let n := (← get).fresh
  modify fun st => { st with fresh := n + 1 }
  pure (.deref s!"$ref{100000 + n}" e)

/-- The index `i'` of `q`, which stands for the index `i` as written. An element
of a tuple is told by a literal. In the pass that computes nothing, the first
one stands for an unknown one if all have the same type. -/
def indexOf (sc : Scope) (i : Expr) (q : Place) (i' : Expr) : M Expr := do
  if i == i' then return i'
  let some t ← typeOf sc (.place q) | return i'
  let .fn ps r _ := writtenTy t | return i'
  if appliedGeneric? r != some "Tuple" then return i'
  match (plainNorm i').int?, ps.toList.map (·.2.2) with
  | some n, _ => pure (.int n)
  | none, t :: ts => if ts.all (· == t) then pure (.int 0) else pure i'
  | none, [] => pure i'

/-- Whether the type `t`, as written or as declared, is one of variants, whose
subscripts are types (#2059). -/
def isVariantType (t : Ty) : Bool :=
  match writtenTy t with
  | .fn _ g _ => appliedGeneric? g == some "Variant"
  | _ => false

/-- The call of the method with parameters in brackets that reads the part `p`
of a value, or that writes `value` to it, and is written `call`. A setter that
does not fit leaves the element to the getter, which must be there. -/
def partCall (r : Reader) (sc : Scope) (p : OpenPart) (call : Name) (value : Option Expr := none) : M Expr := do
  let m := p.method value.isSome
  let args ← (p.args ++ value.toList).mapM (r.expr sc)
  let m' ← methodOpen r sc p.struct m call (some (.place p.owner)) [] args
  if !p.named && value.isSome && (m'.startsWith "$error" || isNoMatchName m') then
    let sd ← instanceDecl? p.struct (((← get).structs.lookup p.struct).elim p.struct (·.1))
    if !sd.any (·.methods.any (·.name == p.method false)) then
      return ← erroneous sc (.missingMethod (.struct p.struct) (p.method false))
  if m'.startsWith "$error" then return .call m' []
  callMethod r (some p.struct) m
  keep sc p.owner
  pure (.call (methodCallee p.struct m') (.place p.owner :: args))

/-- What `q[i]` is when `q` is a pack of two registers, `_RegisterPackType[A, B]`:
the value of one of them, which no code can change. -/
def packPart? (r : Reader) (sc : Scope) (q : Place) (i : Expr) : M (Option Expr) := do
  unless (← get).source.imported.contains "_RegisterPackType" do return none
  let some t@(.struct s) ← typeOf sc (.place q) | return none
  let some ("_RegisterPackType", _) := (← get).structs.lookup (heldStruct s) | return none
  let read (m : Name) : M (Option Expr) := do
    callMethod r (some s) m
    pure (some (.method q m []))
  let i' ← r.expr sc i
  match (plainNorm i').int? with
  | some 0 => read "_read0"
  | some 1 => read "_read1"
  -- An element that is not there, or not known, has no type that can be used.
  | some _ => some <$> erroneous sc (.notPrintable t)
  | none =>
    let running := sc.names.any fun (x, m) => m.isVariable && Expr.names x i
    some <$> erroneous sc (if running then .valueAsType (placeRoot q) else .notPrintable t)

/-- The call of the method with parameters in brackets that reads the place `p`, if one does. -/
def readPart? (r : Reader) (sc : Scope) (p : Place) : M (Option Expr) := do
  if let some e ← parameterPart? r sc p then return some (← r.expr sc e)
  let some part ← openPart? r sc p | return none
  some <$> partCall r sc part (Print.exprText 0 (.place p))

/-- One step of the reading of a place. -/
def placeStep (r : Reader) (sc : Scope) (p : Place) : M Place := do
  match ← r.known sc p with
  | some .dynamic => if sc.static then heldPlaceOf (← use r sc (placeRoot p) .dynamic) else pure p
  | some (.value (.place q) _) => pure q
  | some (.held q) => if sc.static then heldPlaceOf (← use r sc (placeRoot p) (.held q)) else pure q
  | some m@(.value ..) => heldPlaceOf (← use r sc "" m)
  | some (.type (.struct s)) => pure (.var (heldStruct s))
  | some (.type t) => pure (.var (Print.tyText t))
  | some (.traits _) => pure p
  | some m => heldPlaceOf (← use r sc (placeRoot p) m)
  | none => do
    if let some p ← valueSubscript? r sc p then return ← r.place sc p
    if let some e ← readPart? r sc p then return ← heldPlaceOf e
    match p with
    | .var x => do
      if let some (h, parts) := nameParts x then
        if (← r.known sc (.var h)).any (·.subscripts) then
          if let some p := subscriptOf h parts then return ← r.place sc p
      pure (.var x)
    | .field q k => do
      let q' ← r.place sc q
      -- `S.m` may name a method of the struct `S`, as a value that something calls.
      if let .var s := q' then
        unless (sc.names.lookup s).any (·.isVariable) do callMethod r (some s) k
      pure (.field q' k)
    | .index q i => do
      if let some (.pack a n texts) ← r.known sc q then
        return .var (packSlot (bareName a.name) (← packIndex r sc n texts i))
      if (← r.known sc q) matches some (.type _) then
        return ← heldPlaceOf (← erroneous sc (.arityMismatch (placeRoot q) 0 1))
      if let some (.value _ t) ← r.known sc q then
        if let some err := unreadIndex? (← get).out t i then return ← heldPlaceOf (← erroneous sc err)
      if let some t ← typeOf sc (.place q) then
        if isVariantType t then if let some (.type u) ← typeOrTraits? r sc i then
          return .index (← r.place sc q) (typeValue u)
      if let some e ← packPart? r sc (← r.place sc q) i then return ← heldPlaceOf e
      let i ← ownIndex r sc (← r.place sc q) i
      pure (.index (← r.place sc q) (← indexOf sc i (← r.place sc q) (← r.expr sc i)))
    | .transferred q => pure (.transferred (← r.place sc q))
    | .deref k e => do
      let e ← r.expr sc e
      -- A loop of compile time repeats its body, and each copy has a place of its own.
      if sc.static || (← get).checking then pure (.deref k e) else heldPlaceOf e

end MojoGrimoire.Comptime
