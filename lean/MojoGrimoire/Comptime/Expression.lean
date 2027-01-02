import MojoGrimoire.Comptime.ParameterParts
import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.Choice
import MojoGrimoire.Comptime.MadeFunctions
import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.ImplicitConstants
import MojoGrimoire.Comptime.Questions
import MojoGrimoire.Comptime.ToldByDefaults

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

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. A
constant that holds a type or a trait stands for its name, as the handle of a
type does, which is a type itself. -/
def use (r : Reader) (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  let named (n : Name) : M Expr :=
    if sc.static then erroneous sc (.valueAsType x) else pure (.call (typeValueName n) [])
  match m with
  | .value e t =>
    if t == lengthTy && !sc.static then return ← runningLength r e
    if t == dtypeTy then return ← runningDType r e
    -- A variable of the type of a literal is none that is known before the run.
    if sc.static && isLiteralType t then return ← erroneous sc (dynamicError x)
    if sc.static then pure e
    else if madeImplicitly (← get).out t then settledConstant e t
    else erroneous sc (.notMaterializable t)
  | .type t => named (Print.tyText t)
  | .traits _ => named x
  | .types .. => erroneous sc (.valueAsType x)
  | .family g .. =>
    let source := (← get).source
    if source.structs.any (·.name == g) && !source.cases.any (·.name == g) then named (openTypeName g) else
    let several := source.funs.countP (·.name == g)
    if several == 1 && !sc.static then named (openFunctionName g) else
      erroneous sc (if several > 1 then .ambiguousCall g else .arityMismatch g 0 0)
  | .handle t => if (handledFunction? t).isSome then erroneous sc (.valueAsType x) else named s!"Reflected[{Print.tyText t}]"
  | .question .. | .fieldTypes _ => erroneous sc (.valueAsType x)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))
  | .pack .. => if sc.static then erroneous sc (dynamicError x) else outside s!"`{x}` as a value, which holds arguments of several types"
  | .held p => if sc.static then erroneous sc (dynamicError x) else pure (.place p)
  | .uncaptured => erroneous sc (.notCaptured x)
  | .nested g => outside s!"the function `{g}`"

/-- Whether the argument `e` in brackets is a name, a type or a literal, which nothing computes. -/
def isWritten (e : Expr) : Bool :=
  (literalType? e).isSome || e matches .bool _ | .funRef _ | .place (.var _) | .call "$type" _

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

/-- Checks the argument `a` of a call that does not fit by itself: an error of its own comes
before that of the call. What only a parameter gives a type, such as `[]`, `{x=1}`, `.c` or the name
of a function or a method, has none. -/
def checkArgument (r : Reader) (sc : Scope) (a : Expr) : M Unit := do
  let a := (splitKeyword a).2
  if startsExpected a then return
  let named := a matches .place _ | .funRef _
  match ← r.wrong sc a with
  | some (.invalidType ..) => return
  | some (.unsupportedBoundMethod _) | some (.ambiguousCall _) => if named then return
  | _ => pure ()
  let out := (← get).out
  let untyped := match a with
    | .place (.var f) => f == "None" || isAmbiguousName f || out.funs.any (baseName ·.name == f)
    | .place (.field _ m) => out.structs.any (·.methods.any (baseName ·.name == m))
    -- A variable that holds an operand.
    | .transfer (.var x) => x.startsWith "$"
    | .list _ [] => true
    | .call f es => f == namedBraces || f == setCall && es.isEmpty
    | _ => false
  unless untyped || (markIn? [a]).isSome do addExtra (.discard a)

/-- Rejects a call that gives the brackets `args` the type of a function of the program for a parameter of `own`, where
the value of this type is a `lambda` that the call leaves out: each function has a type of its own (#2504). `params` are
the values of the parameters, `filled` the arguments with their types and `defaults` the default values of `ps`. -/
def refuseDefaults (sc : Scope) (own : List CtParam) (args : List BracketArg) (params : List (Name × Meaning)) (ps : List Param)
    (filled : List (Ty × Expr)) (defaults : List (Name × Expr)) : M Unit := do
  let written := (assignArgs "" own args).toOption.getD []
  for (x, e) in defaults do
    let some q := ps.find? (·.name == x) | continue
    let .struct f := q.ty | continue
    if e matches .place _ || filled.any (·.1 == q.ty) || !written.any (fun (p, es) => p.name == paramName f && !es.isEmpty) then continue
    if let some (.type t@(.fn ..)) := params.lookup (paramName f) then reject sc (.typeMismatch t .unknown)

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
      inferCall r sc own (key i) fd.params args (telling given) f (outer := [])
    fitsOpened r sc fd.params (params ++ own.names) given
    unless brackets.isEmpty do refuseDefaults sc (openFrom sig start) brackets params fd.params given ((source.defaults.lookup (key i)).getD [])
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
    if let some e := layoutMisfit? (brackets.map (·.2)) then return ← erroneous sc e
  let st ← get
  let cs := (← candidates g).filter fun (i, _) => !st.hides (key i)
  let [(i, fd, sig)] := cs | do
    let rivals := cs.zipIdx.map fun ((i, fd, sig), k) => (({ index := k, key := key i, params := fd.params, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownVariable g)
      bound i fd c.sig
    match ← chosenRival r sc g call (rivals.map (·.1)) [] args bind with
    | .error f => return misfitCall f args
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownVariable g)
      return ← caught (do run i (← bind c)) (erroneous sc)
  caught (do run i (← bound i fd sig)) fun e => do
    -- A name in the brackets that nothing declares, and what must be computed there, come before the arguments.
    let bracketsFirst := e matches .unknownVariable _ || e matches .valueAsType _ && !brackets.all (isWritten ·.2)
    unless !brackets.isEmpty && bracketsFirst do args.forM (checkArgument r sc)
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
  let st ← get
  let p := st.source
  let all := ((sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.filter fun (_, k) => !st.hides (s ++ "." ++ overloadName m k)).map
    fun ((fd, i), k) => (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let key (i : Nat) := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
  let own (i : Nat) (fd : FunDecl) := if sd.staticAt i then fd.params else fd.params.drop 1
  -- The receiver of `S.m(…)` is an argument like any other, which a `*xs` does not take. Those of an operator
  -- come without theirs.
  let filled (i : Nat) (fd : FunDecl) : Except Misbinding (List (Ty × Expr)) :=
    match filledBy p (key i) (own i fd) args, filledBy p (key i) (withSelf s fd).params args with
    | .error _, .ok given => .ok given
    | .ok given, all => .ok (if receiver.isNone then all.toOption.getD given else given)
    | .error why, _ => .error why
  let takesReceiver (i : Nat) (fd : FunDecl) : Bool :=
    receiver.isNone && !sd.staticAt i && (filledBy p (key i) (withSelf s fd).params args).isOk
  let bound (i : Nat) (fd : FunDecl) (sig : CtSig) : M (List (Name × Meaning)) := do
    let ps := if takesReceiver i fd then (withSelf s fd).params else own i fd
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit m ps.length args.length why)
    let params ← bindParams r sc m sig names brackets (ps := ps) (key := key i) fun f =>
      inferCall r sc { names, within := declScope s } (key i) ps args (telling given) f
    fitsOpened r sc fd.params (params ++ names) given
    pure params
  let [(i, fd, sig)] := all | do
    -- A static method that a value calls takes no receiver, which says nothing of how well the call fits (#1917).
    let receiver := if all.all fun (i, _, _) => sd.staticAt i then none else receiver
    let takesNone (i : Nat) : Bool := receiver.isSome && sd.staticAt i
    let rivals := throughTrait st receiver m <| all.zipIdx.map fun ((i, fd, sig), k) =>
      let ps := (withSelf s fd).params
      let ps := if takesNone i then ⟨.read, "$receiver", .struct "Self"⟩ :: ps else ps
      (({ index := k, key := key i, params := ps, added := if takesNone i then 1 else 0, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownAttribute s m)
      bound i fd c.sig
    match ← chosenRival r sc m call (rivals.map (·.1)) names (receiver.toList ++ args) bind with
    | .error m => return m
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownAttribute s m)
      return ← if c.sig == {} then pure m else do requestMethod r x i (← bind c)
  caught (do requestMethod r x i (← bound i fd sig)) fun e => do
    args.forM (checkArgument r sc)
    -- An argument that does not fit comes before a `where` that does not hold.
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => mentions p.name x
    if let .ok given := if receiver.isSome then filledBy p (key i) (own i fd) args else filled i fd then
      -- The receiver is no value of its own.
      for (t, a) in given.drop (if takesReceiver i fd then 1 else 0) do
        if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with names, static := true } t) (some a))
        modify fun st => { st with fresh := st.fresh + 1 }
    marked e

end MojoGrimoire.Comptime
