import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Check.LiteralConvert
import MojoGrimoire.Check.Ref

/-!
The assignment of a subscript of a struct (#191). Inference makes
`q[i] = v` a call of the struct's `__setitem__` when it declares one,
which the checker checks as any call, after what the compiler checks
first (`checkSetter`). A subscript of a struct that declares
`__getitem__` but not `__setitem__` is what the getter gives, and is
assigned only through a reference that may be changed through
(`valueSubscript`, `assignGetter`). A store into an element of an `Int`
calls the getters in its index after the value (`bareIntElemIndices`). A subscript of a struct that declares
`__setitem__` but not `__getitem__`, read or in a place assigned to, is
`missingMethod` of its getter, which the compiler reports once it has
typed the subscript's receiver, before its index and the value
(`rejectSetterOnly`, #296, #298).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The call of the getter that the subscript `p` reads, when `p` is one of
a struct that declares `__getitem__` but not `__setitem__`: the subscript
is what the getter gives, and its assignment is checked through it
(`assignGetter`, #191). -/
def valueSubscript (prog : Program) (p : Place) : CheckM (Option Expr) := do
  if let .index q i := p then
    -- An index inside `q` has its error before a member that `q` lacks (#1479).
    let t ← tryCatch (placeTy prog q) fun err => do typePlace prog q; throw err
    if let .struct s := t then
      if (findStruct prog s).any fun sd =>
          (findMethod sd (getterOf i)).isSome && (findMethod sd (setterOf i)).isNone then
        return some (.call (methodCallee s (getterOf i)) [.place q, indexValue i])
  pure none

/-- Rejects the place `p`, assigned to, when it holds a subscript `q[i]` of
a struct that declares `__setitem__` but not `__getitem__`: `missingMethod`
of `__getitem__`, or `__setattr__` but not `__getattr__` for an attribute, as the compiler reports it once it has typed `q`, from
its variable outward (`typePlace`), and before it looks at `i`, at the
value assigned, or at what a later pass checks, such as a read of a moved
or uninitialized receiver, or a literal of `Int`s of the wrong length
(#296). The subscript nearest `p`'s variable is the one reported. A place
whose type is unknown, such as one read through a getter, is left to the
checking that reports its error. -/
def rejectSetterOnly (prog : Program) : Place → CheckM Unit
  | .var _ | .deref .. => pure ()
  | .field q _ | .transferred q => rejectSetterOnly prog q
  | .index q i => do
    rejectSetterOnly prog q
    let t ← tryCatch (placeTy prog q) fun _ => pure .unknown
    rejectMisfit (missingGetter prog i (← get).resolved (some t)) do
      typePlace prog q

/-- Checks `q[i] = e`, an assignment of the subscript `p` of a struct that
declares `__getitem__` but not `__setitem__`, given `g`, the call of its
getter (`valueSubscript`), and `value`, which checks `e` against a type.
The compiler first types the call, by reference: its type errors and its
implicit copies come first, but not a later pass's errors, such as a read
of a moved receiver. A getter that returns a value, or a reference that
may not be changed through, gives a place that may not change:
`immutablePlace`, before those later errors and before `e` is checked.
Inference assigns through a reference that may be changed, as through the
reference that a call returns (`MojoGrimoire.Parse.bindTarget`, #1582), so
one that reaches the check is `notAList`, once `e` is checked against the
type it points to. -/
def assignGetter (prog : Program) (p : Place) (g : Expr) (value : Ty → CheckM Unit) :
    CheckM Unit := do
  let s0 ← get
  let _ ← inTypePhase (checkExprAs prog true g)
  set s0
  unless (← locOf prog g) matches some (_, true) do throw (CheckError.immutablePlace p)
  let t ← checkExprAs prog true g
  if let (some (_, true), .index q _) := (← locOf prog g, p) then
    value t
    throw (CheckError.notAList (← placeTy prog q))
  throw (CheckError.immutablePlace p)

/-- Checks the operand `e` by reference, and a literal through its
elements, those of a literal inside it included, so that none of them is
copied, while the copies inside them, such as a call's arguments, are
still checked (`checkSetter`, #1417). -/
def recheckByRef (prog : Program) : Expr → CheckM Unit
  | .list _ es => es.attach.forM fun ⟨e, _⟩ => recheckByRef prog e
  | e => discard (checkExprAs prog true e)
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [Expr.list.sizeOf_spec]
  omega

/-- Checks the literal of the elements `es` that `q[i] = [...]` assigns,
where the getter gives the type `t` and the setter takes `params`. The
literal initializes a value of the type `t`: its elements convert in order
(`convertElems`, #1397), or, where `t` takes no literal, it fits no
initializer of `t` once its elements are typed, as an array literal of the
wrong length fits none. The literal is then built, which copies its
elements (`copyElems`), and when the value does not fit the setter's last
parameter, the mutability of `q` comes before that misfit. An `Int`
literal of the wrong length fails later. -/
def setterLiteral (prog : Program) (q : Place) (t : Ty) (params : List Param) (es : List Expr) :
    CheckM Unit := do
  match literalElemTarget t with
  | some u =>
    convertElems prog u es
    if let .array _ n := t then
      unless es.length == n do throw (CheckError.noMatchingInit t)
  | none => rejectAfter (ownArgs prog es) (CheckError.noMatchingInit t)
  copyElems prog es
  if let self :: rest := params then
    if let some p := rest.getLast? then
      tryCatch (expectArg .call p.ty t) fun err => do
        if self.conv == .mutable && !((← locOf prog (.place q)) matches some (_, true)) then
          throw (CheckError.immutablePlace q)
        throw err

/-- What the setter's argument `v` converts, when `v` is the conversion of the
value of `q[i] = v`, which a hidden variable holds: only a conversion takes
its value, as inference makes a written construction before (#1753). -/
def storedValue : Expr → Expr
  | v@(.call _ (a :: _)) | v@(.withDrops (.call _ (a :: _)) _ _ _) =>
    match a with
    | .place p => if isCondValue p then a else v
    | .transfer p => if isCondValue (.transferred p) then a else v
    | _ => v
  | v => v

/-- Checks what the compiler checks of `q[i] = v` before it calls the
setter, when `e` is the call `S.__setitem__(q, i, v)` that inference makes
of it (#191): the resolution of the getter, then of the setter, once `q`
is typed (`resolveCallee`, #231), then the types of the call of the getter `q[i]`, which is not
made, so neither its implicit copies, nor a function value of the index
that needs a conversion only a name permits (`lateFnConversion`, which the setter's own
call reports later) unless an index's own expression has it (`ownArgs`),
nor a rejected cycle that copying its arguments or result finds, nor a later pass's errors count, though a
cycle inside the receiver or an index does: each is checked again by
reference, the elements of a literal index one by one, then
the type of `v` against what the getter gives (`typeArg`), before the setter
converts it (`storedValue`), a literal as `setterLiteral` says. That the
getter raises does not matter, since it is not called. The state is left as
it was. -/
def checkSetter (prog : Program) (e : Expr) : CheckM Unit := do
  let .call f (.place q :: args) := e | pure ()
  let some getter := pairedMethod prog getterFor (calleeName f) | pure ()
  -- The value is the setter's last parameter. Only a call that the program writes gives it before an index.
  let ts := (calleeTurns f).1
  if !ts.isEmpty && ts.getLast? != some args.length then return
  let last := if ts.isEmpty then args.length - 1 else ts.idxOf args.length - 1
  let some v := args[last]? | pure ()
  let indices := args.eraseIdx last
  let g := turnedCallee (ts.filter (· != args.length)) getter
  let s0 ← get
  modify ({ · with raises := true })
  inTypePhase do
    resolveCallee prog g (typePlace prog q)
    resolveCallee prog f (typePlace prog q)
    let getter := Expr.call g (.place q :: indices)
    try let _ ← checkExprAs prog false getter
    catch err =>
      if err matches .recursiveStruct _ then
        for a in .place q :: indices do recheckByRef prog a
      else if (match err with | .typeMismatch e a => lateFnConversion e a | _ => false) then
        ownArgs prog indices
        discard (withoutCopies (checkExprAs prog false getter))
      else if err matches .implicitCopy _ then ownArgs prog indices
      else throw err
    if let (.ok get, .ok set) := (callSig prog g, callSig prog f) then
      -- The origins that the types name are those of the receiver (#1820).
      let opened ← match ← placeTy prog q with
        | .struct s => pure (openedTy s)
        | _ => pure id
      let element := opened get.result
      match v with
      | .list _ es | .withDrops (.list _ es) .. =>
        setterLiteral prog q element (set.params.map fun p => { p with ty := opened p.ty }) es
      | v =>
        let v := if set.params.getLast?.any (·.ty == get.result) then v else storedValue v
        let t ← typeArg prog v
        -- A text of the program becomes a view only where the elements name no place.
        if (t matches .str _ | .listIter _ (.held _ .static) || t == staticText) && holdsPointer element && !converts t element then
          throw (.unprovenConstraint "__init__")
        -- The setter's own call tells whether the origins agree.
        unless alikeButOrigins t get.result do expect get.result t
  set s0

/-- The indices of `p`, an element of an `Int`, and of each element of an
`Int` that holds it, which a store reads after its value (#1582). -/
def intElemIndices (prog : Program) : Place → CheckM (List Expr)
  | .index q i => do
    if (← placeTy prog q).isNum then pure (i :: (← intElemIndices prog q)) else pure []
  | _ => pure []

/-- The place `p` with the index of each element of an `Int` in it bare of
the drops of the getter it calls: a store calls that getter after its
value, and destroys what the getter destroys only then, but for what it
reads, which the store rechecks (`intElemIndices`, #1582). -/
def bareIntElemIndices (prog : Program) : Place → CheckM Place
  | .index q i => do
    let q' ← bareIntElemIndices prog q
    if (← placeTy prog q).isNum then
      if let .withDrops g@(.call ..) _ _ _ := i then return .index q' g
    pure (.index q' i)
  | p => pure p

end MojoGrimoire.Check
