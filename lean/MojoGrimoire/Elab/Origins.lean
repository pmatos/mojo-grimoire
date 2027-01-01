import MojoGrimoire.Elab.BlockBindings
import MojoGrimoire.Elab.LentParams
import MojoGrimoire.Elab.Live
import MojoGrimoire.Elab.PointerSlots
import MojoGrimoire.Elab.Valued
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

mutual
/-- The type of the place `p`, if the variables `env` give it one. A value
that a call returns, or a copy or a literal makes, held in a hidden variable, has the type
of what makes it, before that variable is declared (#1599). -/
def placeTyOf (prog : Program) (env : TyEnv) : Place → Option Ty
  | .var x => env.lookup x
  | .field p f => (placeTyOf prog env p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => (placeTyOf prog env p).bind fun t => (elementOf prog t).toOption
  | .transferred p => placeTyOf prog env p
  | .deref _ (.copy p) | .deref _ (.temp _ (.copy p)) => placeTyOf prog env p
  | .deref _ (.list t _) | .deref _ (.temp _ (.list t _)) => some t
  | .deref _ (.listInit u _) | .deref _ (.temp _ (.listInit u _)) => some (.list u)
  | .deref _ (.temp x e) => env.lookup x <|> (refCallee prog env e).map (·.1.result) <|> calledResult? e
  | .deref _ e => (refCallee prog env e).map (·.1.result) <|> calledResult? e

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

/-- Whether the operation at the top of `e` is a call that returns a
reference, which a declaration or an assignment then copies. -/
def returnsRef (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  (refCallee prog env e).any (·.1.origin.isSome)

/-- Whether the value of `e` is a view: a copy of one, one of two that `and`
or `or` picks, or one that a place holds or a call returns. A copy of a view
shows what the view shows (#1225): it points where the view does, and
`a and b` of two views where either does (`locSlots`). -/
def givesView (prog : Program) (env : TyEnv) : Expr → Bool
  | .place p | .copy p => (placeTyOf prog env p).any isView
  | .binary op a _ => (op == .and || op == .or) && givesView prog env a
  | .withDrops e .. => givesView prog env e
  | e => (refCallee prog env e).any (isView ·.1.result)

mutual
/-- The slots that the located operand `e` may point into: those of a place,
or those of the origin arguments of a call that returns a reference, the
receiver of a method among them, which may be such a call in turn. A value
that holds pointers keeps what they may point to (#1822). -/
def locSlots (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Place
  | .place p => sl.of p
  | .copy p => if givesView prog env (.copy p) then sl.of p else []
  | .binary op a b =>
    if givesView prog env (.binary op a b) then union (locSlots prog sl env a) (locSlots prog sl env b) else []
  | .call f args =>
    match callSig prog f with
    | .ok sig => union (originArgs prog sl env sig.originNames sig.params args)
      (givenPointed prog sl env sig (.call f args))
    | .error _ => []
  | .method p m args =>
    match (placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption with
    | some sig =>
      let os := sig.originNames
      let self := match pointeeSlots prog sl env p m with
        | some ps => ps
        | none => if sig.self.any (fun self => os.contains self.name && !receiverByCopy p self) then sl.of p else []
      union (union self
          ((sig.self.elim [] fun self => openedBy prog sl env os self (.place p)).flatMap fun q => sl.of q.place))
        (union (originArgs prog sl env os sig.params args) (givenPointed prog sl env sig (.method p m args)))
    | none => []
  | .withDrops e _ _ _ => locSlots prog sl env e
  | .temp x _ => sl.of (.var x)
  | .transfer p => sl.held p
  | .list t es => if makesEmpty (.list t es) then [] else if namesAny t then sl.inScope env else sl.pointed t
  | _ => []

/-- The slots of the arguments `args` passed to the parameters named `os`
among `params`: those of `p` for a transfer `p^` passed `var`, which the
call takes in place (#888). A copy is a distinct temporary, so the
source of that copy is free to die once the argument is loaded; a view
passed `var` still shows what the caller holds (#1225). -/
def originArgs (prog : Program) (sl : Slots) (env : TyEnv) (os : List Name) :
    List Param → List Expr → List Place
  | prm :: prms, a :: args =>
    let rest := originArgs prog sl env os prms args
    if os.contains prm.name then
      union (match prm.conv, a with
        | .owned, .transfer p => sl.of p
        | .owned, _ => if isView prm.ty then locSlots prog sl env a else []
        | _, _ => locSlots prog sl env a) rest
    else union ((openedBy prog sl env os prm a).flatMap fun q => sl.of q.place) rest
  | _, _ => []
end

/-- The slots that the reference `e` names may point into, and its type. -/
def refSlots (prog : Program) (sl : Slots) (env : TyEnv) (e : Expr) :
    List Place × Option Ty :=
  match e with
  | .place p => (sl.of p, placeTyOf prog env p)
  | e =>
    let t := (refCallee prog env e).map (·.1.result)
    -- The type of a pointer names the places of the call, not those of the callee (#1225).
    (locSlots prog sl env e, if t.any holdsPointer then exprTyAt prog (originEnv sl env) e <|> t else t)

/-- A direct reference needs only its first type and its location. -/
def boundSlots (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Place × Option Ty
  | .place (.var x) => (sl.of (.var x), sl.typeAt env x)
  | e => refSlots prog sl env e

@[csimp] theorem refSlots_eq_bound : refSlots = boundSlots := by
  funext prog sl env e
  unfold boundSlots
  split <;> rfl

/-- The place `p` as origins, with each reference variable in it replaced by
what that reference may point into (`Slots.binds`). A part of a reference has
the same path in its origin, unless a call returned the reference: then the
part may lie anywhere in the origin, which is `whole`, and is the origin's
place (#1589). Its steps are those the program writes all the same, which
order the origins of one reference (`compareOrigins`). -/
def expandPlace (prog : Program) (sl : Slots) (env : TyEnv) : Place → List Origin
  | .var x | .deref x _ =>
    match BlockTable.read BlockTable.sameBinds sl.scope.binds sl.binds x with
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
each `whole`, and those of a view that is copied or picked. -/
def refPlaces (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Origin
  | .place p => expandPlace prog sl env p
  | .call f args =>
    match callSig prog f with
    | .ok sig => wholeOrigins (originPlaces prog sl env sig.originNames sig.params args)
    | .error _ => []
  | .method p m args =>
    if let some os := pointeeOrigins prog sl env p m then os else
    match (placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption with
    | some sig =>
      let os := sig.originNames
      wholeOrigins (union
        (union (if sig.self.any (fun self => os.contains self.name && !receiverByCopy p self) then expandPlace prog sl env p else [])
          ((sig.self.elim [] fun self => openedBy prog sl env os self (.place p)).map partOrigin))
        (originPlaces prog sl env os sig.params args))
    | none => []
  | .withDrops e _ _ _ => refPlaces prog sl env e
  | .temp x _ => expandPlace prog sl env (.var x)
  | .copy p => if givesView prog env (.copy p) then expandPlace prog sl env p else []
  | .binary op a b =>
    if givesView prog env (.binary op a b) then union (refPlaces prog sl env a) (refPlaces prog sl env b) else []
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
        | .owned, _ => if isView prm.ty then refPlaces prog sl env a else []
        | _, _ => refPlaces prog sl env a) rest
    else union ((openedBy prog sl env os prm a).map partOrigin) rest
  | _, _ => []
end

/-- The variable a place starts from: the hidden one that holds a call's
value for a member of it. -/
def rootOf : Place → Name
  | .var x | .deref _ (.temp x _) | .deref x _ => x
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
        | some (.num _) => .intElem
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

/-- The slots and types in scope after a statement. A declaration enters
only the remainder of its own block. Each branch inherits the incoming
scope and can bind a reference to its own origins. A pointer to any origin may point to each
variable that holds a value then (`Slots.reach`). -/
def scopeAfter (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : Slots × TyEnv :=
  match s with
  | .decl x t init =>
    let aliases := if iteratorArray t || holdsPointer t then (aliasName x t, heldSlots sl t init) :: sl.aliases
      else sl.aliases
    ((Slots.past prog env [(x, t)] { sl with aliases } s).reach ((x, t) :: env), (x, t) :: env)
  | .refDecl x e =>
    let (os, t) := refSlots prog sl env e
    let targets := (refTarget sl e).elim sl.targets fun q => (x, q) :: sl.targets
    let new := (t.map (x, ·)).toList
    let types := new ++ env
    ((Slots.past prog env new { sl with
        aliases := (x, os) :: sl.aliases, binds := (x, refPlaces prog sl env e) :: sl.binds, targets } s).reach types, types)
  | .pass => (sl, env)
  | s => ((Slots.past prog env [] sl s).reach env, env)

def indexedAfter (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : Slots × TyEnv :=
  refreshed (scopeAfter prog sl env s)

@[csimp] theorem scopeAfter_eq_indexed : scopeAfter = indexedAfter := by
  funext prog sl env s
  exact (refreshed_eq _).symm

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
  let own : Slots := { fieldwise, parts, aliases := [], binds := [], targets := [], kept := [] }
  let types := params.map fun p => (p.name, p.ty)
  ({ own with
    aliases := own.pointers types
    anywhere := anyHolders types
    looked := anyPointers types
    unvalued := .pure ((params.filter (·.conv == .out)).map (·.name))
    kept := paramSlots [.mutable] params ++ paramParts [.mutable] params parts } : Slots).reach types

def indexedSlots (fields : List (Name × List Name)) (parts : List Place) (ps : List Param) : Slots :=
  (slotsOf fields parts ps).indexed (ps.map fun p => (p.name, p.ty))

@[csimp] theorem slotsOf_eq_indexed : slotsOf = indexedSlots := by
  funext fields parts ps
  exact (Slots.indexed_eq _ _).symm

/-- The parameters of a call of `f`, as its signature says, those of the
standard library's `range` for it, and none for another callee with no
signature, such as `len`. -/
def callParams (prog : Program) (f : Name) : List Param :=
  match callSig prog f with
  | .ok sig => sig.params
  | .error _ => if builtinRange prog f then rangeParams 3 else []

/-- Whether a call is done with what the argument of the parameter `prm`
shows once the argument is read: when it is passed by value, unless it is a
view, whose elements the call still reads (#1225), or holds a pointer, whose
target the call may read (#1822), or the call of `f` lends it (`isLent`). -/
def readsOnce (prog : Program) (prm : Param) (f : Name := "") : Bool :=
  passedByValue prog prm && !isView prm.ty && !holdsPointer prm.ty && !isLent prog f prm

/-- Whether each argument of a call of `f` is passed by value, when it is a
place, as its parameters say (`callParams`). `len`, which has none, takes
its list by reference. The standard library's `range` reads its bounds by
value. -/
def callModes (prog : Program) (f : Name) : List Bool :=
  (callParams prog f).map (readsOnce prog · f)

/-- The parameters of the function type `t` (`fnParamList`), and none for
any other type. -/
def valueParams : Ty → List Param
  | .fn ps _ _ => fnParamList ps
  | _ => []

/-- Whether the callee `c` and each argument of the call of `c`, a value of the
function type `t`, is passed by value: the callee always, as a function
value is, and each argument as the parameters of `t` say. `external_call` is generic, so it
borrows each argument until the C function returns, a number too (#2509). -/
def valueModes (prog : Program) (t : Ty) (c : Expr) : List Bool :=
  true :: (valueParams t).map fun prm => (foreignCallee? c).isNone && readsOnce prog prm

/-- The signature of the method `m` called with `n` arguments on the
receiver `p`, in the variables `env`, if it has one. -/
def methodSigOn (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) : Option Signature :=
  (placeTyOf prog env p).bind fun t => (methodSig prog t m n).toOption

/-- Whether each argument of the method `m` of a value of type `t`, with the parameters `ps`, is read once. A search
of a list compares the struct that it is given where it is, also one passed in registers (#2507). -/
def argModes (prog : Program) (t : Option Ty) (m f : Name) (ps : List Param) : List Bool :=
  let searches := searchMethods.contains (listMethodName m) && !(t matches some (.struct _))
  ps.map fun prm => readsOnce prog prm f && !(searches && prm.ty matches .struct _)

/-- Whether the receiver `p` of a call of the method `m` with `n` arguments,
and each argument, is passed by value, as the method's signature says. The
receiver of `copy` is read by the call. -/
def methodModes (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) :
    Bool × List Bool :=
  let methodOf m := match placeTyOf prog env p with | some (.struct s) => methodCallee s m | _ => m
  (fun modes : Bool × List Bool => (m != "copy" && modes.1, modes.2)) <|
  match methodSigOn prog env p m n with
  | some sig =>
    -- A comparison of pointers reads only the pointers (#1822).
    if sig.self.any (isPointer ·.ty) && sig.result == .bool then (true, sig.params.map fun _ => true)
    else (sig.self.any (readsOnce prog), argModes prog (placeTyOf prog env p) m (methodOf m) sig.params)
  | none => (false, [])

end MojoGrimoire.Elab
