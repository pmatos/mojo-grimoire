import MojoGrimoire.Elab.Live
import MojoGrimoire.Check.Ref
import MojoGrimoire.Check.Exit
import MojoGrimoire.Check.FnTypes

/-!
The slots that each reference of a function body may point into.

A reference bound with `ref r = e` points into the slots of the place `e`,
or, when `e` calls a function or a method that returns a reference, into
the slots of the arguments passed to the parameters its origin names, the
receiver of a method among them; an argument that is such a call points
into the slots of its own origin arguments. Elaboration counts
every use of `r` as a use of those slots, so that the values a reference
may point into live as long as it is used: Mojo extends their lifetimes to
the reference's last use. Binding the reference is no use of a bare or
field place, though: a binding that nothing uses keeps no value alive,
while a subscript or `q^` on the way is read.

Each reference also records the places it may point into, with each
reference among them replaced by its own, so that a value built in place
can be told apart from them (`Slots.binds`).

To find the signature of the method a call names, elaboration needs the
type of the receiver. It follows the types of the variables declared so far, which a
body that the checker accepts gives.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types of the variables declared so far, by name. -/
abbrev TyEnv := List (Name × Ty)

mutual
/-- The type of the place `p`, if the variables `env` give it one. -/
def placeTyOf (prog : Program) (env : TyEnv) : Place → Option Ty
  | .var x => env.lookup x
  | .field p f => (placeTyOf prog env p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => (placeTyOf prog env p).bind fun t => (indexedOf t).toOption
  | .transferred p => placeTyOf prog env p
  | .deref _ e => (refCallee prog env e).map (·.1.result)

/-- The signature of what the expression `e` calls, with its arguments, the
receiver of a method first. -/
def refCallee (prog : Program) (env : TyEnv) : Expr → Option (Signature × List Expr)
  | .call f args => (callSig prog f).toOption.map (·, args)
  | .method p m args =>
    ((placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption).map
      (·, .place p :: args)
  | .withDrops e .. => refCallee prog env e
  | _ => none
end

mutual
/-- The slots that the located operand `e` may point into: those of a place,
or those of the origin arguments of a call that returns a reference, the
receiver of a method among them, which may be such a call in turn. -/
def locSlots (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Place
  | .place p => sl.of p
  | .call f args =>
    match callSig prog f with
    | .ok sig => originArgs prog sl env (sig.origin.getD []) sig.params args
    | .error _ => []
  | .method p m args =>
    match (placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption with
    | some sig =>
      let os := sig.origin.getD []
      union (if sig.self.any (fun self => os.contains self.name && !receiverByCopy p self) then sl.of p else [])
        (originArgs prog sl env os sig.params args)
    | none => []
  | .withDrops e _ _ _ => locSlots prog sl env e
  | .temp x _ => sl.of (.var x)
  | _ => []

/-- The slots of the arguments `args` passed to the parameters named `os`
among `params`: those of `p` for a transfer `p^` passed `var`, which the
call takes in place (#888). A copy is a distinct temporary, so the
source of that copy is free to die once the argument is loaded. -/
def originArgs (prog : Program) (sl : Slots) (env : TyEnv) (os : List Name) :
    List Param → List Expr → List Place
  | prm :: prms, a :: args =>
    let rest := originArgs prog sl env os prms args
    if os.contains prm.name then
      union (match prm.conv, a with
        | .owned, .transfer p => sl.of p
        | .owned, _ => []
        | _, _ => locSlots prog sl env a) rest
    else rest
  | _, _ => []
end

/-- The slots that the reference `e` names may point into, and its type. -/
def refSlots (prog : Program) (sl : Slots) (env : TyEnv) (e : Expr) :
    List Place × Option Ty :=
  match e with
  | .place p => (sl.of p, placeTyOf prog env p)
  | e => (locSlots prog sl env e, (refCallee prog env e).map (·.1.result))

/-- The place `p` as origins, with each reference variable in it replaced by
what that reference may point into (`Slots.binds`). A part of a reference has
the same path in its origin, unless a call returned the reference: then the
part may lie anywhere in the origin, which is `whole`, and is the origin's
place (#1589). Its steps are those the program writes all the same, which
order the origins of one reference (`compareOrigins`). -/
def expandPlace (prog : Program) (sl : Slots) (env : TyEnv) : Place → List Origin
  | .var x | .deref x _ =>
    match sl.binds.lookup x with
    | some os => os
    | none => [{ place := .var x, steps := [] }]
  | .field p f => (expandPlace prog sl env p).map fun o =>
    { o with place := if o.whole then o.place else .field o.place f, steps := .field f :: o.steps }
  | .index p i =>
    let inArray := (placeTyOf prog env p) matches some (.array ..)
    (expandPlace prog sl env p).map fun o =>
      { o with place := if o.whole then o.place else .index o.place i,
               steps := if inArray then o.steps else .element :: o.steps }
  | .transferred p => (expandPlace prog sl env p).map fun o => { o with place := .transferred o.place }

/-- Whether the place `p` holds a list. -/
def isListPlace (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  match placeTyOf prog env p with
  | some (.list _) => true
  | _ => false

/-- The origins `os` of a reference that a call returns, each `whole`. -/
def wholeOrigins (os : List Origin) : List Origin :=
  os.map ({ · with whole := true })

mutual
/-- The places that the located operand `e` may point into, through
references: those of a place, or those of the origin arguments of a call or
a method that returns a reference, the receiver of a method among them,
each `whole`. -/
def refPlaces (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Origin
  | .place p => expandPlace prog sl env p
  | .call f args =>
    match callSig prog f with
    | .ok sig => wholeOrigins (originPlaces prog sl env (sig.origin.getD []) sig.params args)
    | .error _ => []
  | .method p m args =>
    match (placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption with
    | some sig =>
      let os := sig.origin.getD []
      wholeOrigins (union
        (if sig.self.any (fun self => os.contains self.name && !receiverByCopy p self) then expandPlace prog sl env p else [])
        (originPlaces prog sl env os sig.params args))
    | none => []
  | .withDrops e _ _ _ => refPlaces prog sl env e
  | .temp x _ => expandPlace prog sl env (.var x)
  | _ => []

/-- The places among the arguments `args` passed to the parameters named
`os` among `params`, `p` for a transfer `p^` passed `var` (#888). A copy
passed `var` contributes no source place. -/
def originPlaces (prog : Program) (sl : Slots) (env : TyEnv) (os : List Name) :
    List Param → List Expr → List Origin
  | prm :: prms, a :: args =>
    let rest := originPlaces prog sl env os prms args
    if os.contains prm.name then
      union (match prm.conv, a with
        | .owned, .transfer p => expandPlace prog sl env p
        | .owned, _ => []
        | _, _ => refPlaces prog sl env a) rest
    else rest
  | _, _ => []
end

/-- The variable a place starts from. -/
def rootOf : Place → Name
  | .var x | .deref x _ => x
  | .field p _ | .index p _ | .transferred p => rootOf p

/-- The steps from the variable that `p` starts from down to `p`, from the
variable out, with each index only marked by the kind of container it
subscripts (`MojoGrimoire.Check.ShapeStep`). -/
def placeSteps (prog : Program) (env : TyEnv) : Place → List ShapeStep
  | .var _ | .deref .. => []
  | .field p f => placeSteps prog env p ++ [.field f]
  | .index p _ =>
    let step := if isListPlace prog env p then .listElem
      else match placeTyOf prog env p with
        | some .int => .intElem
        | _ => .arrayElem
    placeSteps prog env p ++ [step]
  | .transferred p => placeSteps prog env p

/-- Whether the paths `ss` and `ts` of two places are apart: the first
fields that differ tell the two places apart, while a place that holds
another, or an element that it holds, is no place apart from it. Elements
are compared by their place, not by their index, since indices may agree at
run time. -/
def apartSteps : List ShapeStep → List ShapeStep → Bool
  | [], [] => false
  | _ :: _, [] => false
  | [], _ :: _ => false
  | s :: ss, t :: ts =>
    match s, t with
    | .field f, .field g => if f != g then true else apartSteps ss ts
    | .listElem, .listElem | .arrayElem, .arrayElem | .intElem, .intElem => apartSteps ss ts
    | _, _ => false

/-- Whether the places `p` and `q` are apart: neither is the other, a
field or an element of it. Two places that start from different variables
are apart; otherwise their paths decide (`apartSteps`). -/
def apartPlaces (prog : Program) (env : TyEnv) (p q : Place) : Bool :=
  rootOf p != rootOf q || apartSteps (placeSteps prog env p) (placeSteps prog env q)

/-- The place that a reference bound to `e` is bound to (`Slots.targets`):
a direct target (`directTarget`), with a reference it
starts from replaced by its own target; none when it starts from a
reference that may point into several places. -/
def refTarget (sl : Slots) : Expr → Option Place
  | .place p => do
    let q ← directTarget p
    let (x, path) := splitPlace q
    match sl.aliases.lookup x, sl.targets.lookup x with
    | none, _ => some q
    | some _, some o => some (graftPlace o path)
    | some _, none => none
  | _ => none

/-- The slots and types in scope after a statement. A declaration enters
only the remainder of its own block. Each branch inherits the incoming
scope and can bind a reference to its own origins. -/
def scopeAfter (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : Slots × TyEnv :=
  match s with
  | .decl x t init =>
    let aliases := if iteratorArray t then
      let origins := (init.toList.flatMap iteratorSources).flatMap sl.of
      (x, origins) :: sl.aliases
      else sl.aliases
    ({ sl with aliases }, (x, t) :: env)
  | .refDecl x e =>
    let (os, t) := refSlots prog sl env e
    let targets := (refTarget sl e).elim sl.targets fun q => (x, q) :: sl.targets
    ({ sl with aliases := (x, os) :: sl.aliases, binds := (x, refPlaces prog sl env e) :: sl.binds, targets },
      match t with | some t => (x, t) :: env | none => env)
  | _ => (sl, env)

mutual
/-- Collect the slots of each call-rooted place in its lexical scope,
after borrowed temporaries have names. The keys are unique across
blocks. Only their origins escape the traversal, never local bindings. -/
def callSlots (prog : Program) (sl : Slots) (env : TyEnv) (acc : Slots) : List Stmt → Slots
  | [] => acc
  | s :: rest =>
    let (here, acc) := s.refCalls.foldl (fun (localScope, all) (x, e) =>
      let os := (x, locSlots prog localScope env e)
      let ps := (x, refPlaces prog localScope env e)
      let extend := fun scope : Slots =>
        { scope with aliases := os :: scope.aliases, binds := ps :: scope.binds }
      (extend localScope, extend all)) (sl, acc)
    let acc := nestedSlots prog here env acc s
    let (next, types) := scopeAfter prog here env s
    callSlots prog next types acc rest
termination_by structural b => b

/-- Each child block sees the enclosing bindings, never its sibling's. -/
def nestedSlots (prog : Program) (sl : Slots) (env : TyEnv) (acc : Slots) : Stmt → Slots
  | .ifElse _ a b => callSlots prog sl env (callSlots prog sl env acc a) b
  | .whileLoop _ body => callSlots prog sl env acc body
  | _ => acc
termination_by structural s => s
end

/-- Slots in scope on entry to a body. The caller keeps its mutable
parameters alive across a return, and the assigned parts of each one. -/
def slotsOf (fieldwise : List (Name × List Name)) (parts : List Place) (params : List Param) :
    Slots :=
  { fieldwise := fieldwise, parts := parts, aliases := [], binds := [], targets := [],
    kept := paramSlots [.mutable] params ++ paramParts [.mutable] params parts }

/-- The assigned parts that the slots `dies` destroy as they die, but those
in `defined`: each part below one of them. A slot destroys the parts it
still holds, so a part that some path leaves in it until it dies is live
up to that point, and its value stays until then (#396). -/
def heldBy (sl : Slots) (dies defined : List Place) : List Place :=
  sl.parts.filter fun q => !defined.contains q && dies.any (belowPlace · q)

/-- The slots live before a simple statement, `live`, with the assigned
parts that the slots dying at it destroy (`heldBy`), but those it defines. -/
def withHeld (sl : Slots) (live after defined : List Place) : List Place :=
  union live (heldBy sl (diff live after) defined)

/-- The slots in scope in the body `body` of a loop whose `break` goes on
with the slots `brk` and whose `continue` with `cont`: a body with a
`break` or a `continue` of its own records them (`Slots.exits`), and
another keeps the slots of the loop. -/
def Slots.atLoop (sl : Slots) (body : List Stmt) (brk cont : List Place) : Slots :=
  if blockOwnExits body then { sl with exits := (brk, cont) } else sl

/-- A body without a `break` or a `continue` of its own keeps the slots of its loop. -/
theorem Slots.atLoop_quiet (sl : Slots) {body : List Stmt} (h : blockOwnExits body = false)
    (brk cont : List Place) : sl.atLoop body brk cont = sl := by
  simp [Slots.atLoop, h]

mutual
/-- The slots live before the statement `s`, given those live after it. A
declaration or an assignment to a whole slot defines it, so it is not live
before unless the value uses it. A `ref` binding uses what its expression
evaluates but not a bare or field place it only locates, so a place whose
last use came earlier dies there, even when an unused reference is bound to
it; a subscript or `q^` on the way is read (`bindUses`). A loop's live slots are those of its
condition, those live after it, and those its body uses before defining
them; one pass through the body reaches that fixed point, since the body's
liveness only adds the slots it uses and keeps or removes the others. A
`return` uses its value and the slots that the caller reads (`kept`), but
those its value replaces (`Slots.atReturn`).
Where a slot dies, at a statement, at the start of a branch, of a loop's
body or after the loop, the assigned parts it still holds are live before
(`heldBy`), so that they die with it; the loop's body then runs again with
them live at its end. A `break` goes on with the slots live after the
innermost loop, and a `continue` with those of its next test
(`Slots.atLoop`). The body's liveness is then `X ↦ G ∪ (X ∩ K)` in the
slots `X` live at its end and at its `continue` statements, so the
loop's head, the least `H` with `H = S ∪ G ∪ (H ∩ K)` where `S` is the
condition's and those live after the loop, is `S ∪ G`: one pass from `S`
reaches it. The body itself is made explicit with the head at its end and
its `continue` statements. -/
def liveStmt (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (after : List Place) : List Place :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => after
  | .decl x _ init =>
    withHeld sl (union (usesOpt sl init) (diff after (.var x :: sl.partsUnder x))) after
      (sl.partsUnder x)
  | .refDecl _ e => withHeld sl (union (bindUses sl e) after) after []
  | .assign p e =>
    if sl.isSlot p then
      let live := union (union (uses sl e) (sl.above p)) (diff after (sl.defines p))
      -- An old value that the value reads dies at the store, with the parts it holds.
      union (withHeld sl live after (sl.defines p))
        (if (uses sl e).contains p then heldBy sl [p] [] else [])
    else withHeld sl (union (uses sl e) (union (union (sl.of p) (indexUses sl p)) after)) after []
  | .expr (.place p) => withHeld sl (union (locatedUses sl p) after) after []
  | .expr e | .discard e => withHeld sl (union (uses sl e) after) after []
  | .print args => withHeld sl (union (usesList sl args) after) after []
  | .ifElse c a b =>
    let yes := liveBlock prog sl env a after
    let no := liveBlock prog sl env b after
    let live := union (uses sl c) (union yes no)
    union live (heldBy sl (union (diff live yes) (diff live no)) [])
  | .whileLoop c body =>
    let start := union (uses sl c) after
    let first := liveBlock prog (sl.atLoop body after start) env body start
    let head := union start first
    match heldBy sl (union (diff head first) (diff head after)) [] with
    | [] => head
    | held =>
      let start := union start held
      union start (liveBlock prog (sl.atLoop body after start) env body start)
  | .ret value =>
    let live := union (retUses sl value) (sl.atReturn value)
    union live (heldBy sl (diff live (sl.atReturn value)) [])
  | .loopExit .breakLoop => sl.exits.1
  | .loopExit .continueLoop => sl.exits.2

/-- The slots live before the block `b`, given those live after it. -/
def liveBlock (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (after : List Place) : List Place :=
  match b with
  | [] => after
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    liveStmt prog sl env s (liveBlock prog next types rest after)
end

/-- The parameters of a call of `f`, as its signature says, those of the
standard library's `range` for it, and none for another callee with no
signature, such as `len`. -/
def callParams (prog : Program) (f : Name) : List Param :=
  match callSig prog f with
  | .ok sig => sig.params
  | .error _ => if builtinRange prog f then rangeParams 3 else []

/-- Whether each argument of a call of `f` is passed by value, when it is a
place, as its parameters say (`callParams`). `len`, which has none, takes
its list by reference. The standard library's `range` reads its `Int`s by
value. -/
def callModes (prog : Program) (f : Name) : List Bool :=
  (callParams prog f).map (passedByValue prog)

/-- The parameters of the function type `t` (`fnParamList`), and none for
any other type. -/
def valueParams : Ty → List Param
  | .fn ps _ _ => fnParamList ps
  | _ => []

/-- Whether the callee and each argument of the call of a value of the
function type `t` is passed by value: the callee always, as a function
value is, and each argument as the parameters of `t` say. -/
def valueModes (prog : Program) (t : Ty) : List Bool :=
  true :: (valueParams t).map (passedByValue prog)

/-- The signature of the method `m` called with `n` arguments on the
receiver `p`, in the variables `env`, if it has one. -/
def methodSigOn (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) : Option Signature :=
  (placeTyOf prog env p).bind fun t => (methodSig prog t m n).toOption

/-- Whether the receiver `p` of a call of the method `m` with `n` arguments,
and each argument, is passed by value, as the method's signature says. -/
def methodModes (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) :
    Bool × List Bool :=
  match methodSigOn prog env p m n with
  | some sig => (sig.self.any (passedByValue prog), sig.params.map (passedByValue prog))
  | none => (false, [])

end MojoGrimoire.Elab
