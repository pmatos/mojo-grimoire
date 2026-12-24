import MojoGrimoire.Check.Env

/-!
The origin of a place, and the types of what calls give, once each origin in
a signature is what the call passes (#1822).

The origin of a variable is the variable, and that of a `ref` what it is bound
to. A field adds a step, and an element of a list too, but an element of an
array has the origin of the array. The place that a pointer names has the
pointer's origin, and one that a call returns the origins of the arguments
that the callee's result names. What holds a value of its own, such as a
literal passed for a parameter, can only be read through a pointer.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A place as the origins know it: its type, its origin, and whether it may
change. -/
structure Located where
  ty : Ty
  origin : PointerOrigin
  kind : PointerKind
  deriving BEq

/-- What is known of the names in scope, each variable a place. -/
abbrev OriginEnv := Name → Option Located

/-- The part of the place `l` that `step` leads to, a value of type `t`. -/
def Located.below (l : Located) (step : OriginStep) (t : Ty) : Located :=
  { l with ty := t, origin := match l.origin with
      | .parts ps => .of (ps.map fun p => { p with steps := p.steps ++ [step] })
      | o => o }

/-- An element of the place `l`, which a subscript names, and the target of a
pointer. The origin of a view is that of the elements that it shows. What a
loop goes through a list with has the origin of the list, and so has the
element that it gives. -/
def Located.element (l : Located) : Option Located :=
  match l.ty with
  | .list t => some (l.below .element t)
  | .array t _ => some { l with ty := t }
  | .listIter t (.pointer k o) => some ⟨t, o, k⟩
  | .listIter t _ => some { l with ty := t }
  | _ => none

/-- What a view of the type `t` of the place `l` shows: its elements, or the bytes
of a text. A view of a text as a text has the origin of the text itself, and so
have the iterators over it (#1820). -/
def Located.shown (l : Located) (t : Ty) : Located :=
  if l.ty == .string && !(isTextSpan t || isTextIter t) then l.below .element (.num (.int .uint8)) else l.element.getD l

/-- The place `l`, or, for an owner that shares its value with nothing (`ownsAlone`),
the element of it that the owner's methods lead to. -/
def Located.owned (l : Located) : Located := if ownsAlone l.ty then l.below .element l.ty else l

/-- The value that the place `l` holds when it is an optional value
(`referent`), and `l.owned` for any other type. -/
def Located.held (prog : Program) (l : Located) : Located :=
  if !isOptionalTy l.ty then l.owned else
  ((do
    let t ← (fieldOf prog l.ty heldField).toOption
    (l.below (.field heldField) t).element) : Option Located).getD l

/-- Whether a value of type `t` goes through elements that it does not hold,
or shows them. -/
def isIterator (t : Ty) : Bool := (t matches .listIter ..) && !isPointer t

/-- One place that is `l` or `m`, of the type of `l`. -/
def Located.join (l m : Located) : Located := ⟨l.ty, l.origin.join m.origin, l.kind.join m.kind⟩

/-- What a callee that takes `l` by the convention `c` may do to it. -/
def passedKind (c : Conv) (l : Option Located) : PointerKind :=
  match c with
  | .mutable | .owned | .deinit | .out => .changing
  | .ref => l.elim .reading (·.kind)
  | .read => .reading

/-- The reference that a call of the signature `sig` gives, whose origin names
the parameters `os`, when it passes `passed`. -/
def referred (sig : Signature) (os : List Name) (passed : List PassedOrigin) : Option Located :=
  let t := substOrigins sig.allParams passed sig.result
  match passed.filter (os.contains ·.name) with
  | [] => if os.any untrackedResults.contains then
      some ⟨t, .untracked, if readsUntracked os then .reading else .changing⟩ else none
  | a :: as =>
    let l := as.foldl (fun l a => l.join ⟨t, .of a.places, a.kind⟩) ⟨t, .of a.places, a.kind⟩
    some (if os.contains sharedOrigin then { l with kind := .changing } else l)

mutual
/-- The place `p`, if its type is known. -/
def placeAt (prog : Program) (env : OriginEnv) : Place → Option Located
  | .var x => env x
  | .field p f => do
    let l ← placeAt prog env p
    let t ← (fieldOf prog l.ty f).toOption
    return l.below (.field f) t
  | .index p _ => do (← placeAt prog env p).element
  | .transferred p => placeAt prog env p
  | .deref x e => env x <|> exprAt prog env e <|> do
    let t ← exprTyAt prog env e
    return ⟨t, .parts [⟨x, []⟩], .reading⟩

/-- The place that the expression `e` gives: a place, or the reference that a
call returns. -/
def exprAt (prog : Program) (env : OriginEnv) : Expr → Option Located
  | .place p => placeAt prog env p
  | .withDrops e .. => exprAt prog env e
  | .call f args => do
    let sig ← (callSig prog f).toOption
    let os ← sig.origin
    let passed := passedArgs prog env sig.params args
    let l ← referred sig os passed
    -- A view of the bytes of a text shows them, as one of a list shows its elements.
    let whole := passed.any fun a => os.contains a.name && a.ty == .string
    return if isView sig.result && whole && !(isTextSpan sig.result || isTextIter sig.result) then l.below .element sig.result else l
  | .method p m args => do
    let l ← placeAt prog env p
    let sig ← (methodSig prog l.ty m args.length).toOption
    let os ← sig.origin
    if isPointer l.ty && pointeeMethod m then return { (← l.element) with ty := sig.result }
    if isIterator sig.result then
      return { (if isView sig.result && !isIterator l.ty then l.shown sig.result else l) with ty := sig.result }
    let self ← sig.self
    let given := l.held prog
    let passed := ⟨self.name, l.ty, given.origin.places, passedKind self.conv (some l)⟩ ::
      passedArgs prog env sig.params args
    referred sig os passed
  | _ => none

/-- The type of the value that `e` gives, if a signature or the type of a
place tells it. -/
def exprTyAt (prog : Program) (env : OriginEnv) : Expr → Option Ty
  | .place p | .transfer p | .copy p => (placeAt prog env p).map (·.ty)
  | .withDrops e .. | .temp _ e => exprTyAt prog env e
  | .call f args => do
    let sig ← (callSig prog f).toOption
    return substOrigins sig.allParams (passedArgs prog env sig.params args) sig.result
  | .method p m args => do
    let l ← placeAt prog env p
    let sig ← (methodSig prog l.ty m args.length).toOption
    let self ← sig.self
    return substOrigins sig.allParams (⟨self.name, l.ty, l.owned.origin.places, passedKind self.conv (some l)⟩ ::
      passedArgs prog env sig.params args) sig.result
  | .int _ => some .int
  | .num x => some (.num x.ty)
  | .bool _ => some .bool
  | .str s => some (.str s)
  | .list t es =>
    if t == .unknown then match elemTyAt prog env es with
      | some u => some (.array u es.length)
      | none => none
    else some t
  | .listInit t _ => some (.list t)
  | _ => none

/-- The type that the elements `es` of a literal share: that of the first,
or, for pointers, one with the origins of all. -/
def elemTyAt (prog : Program) (env : OriginEnv) : List Expr → Option Ty
  | [] => none
  | e :: es => do
    let t ← exprTyAt prog env e
    match elemTyAt prog env es with
    | some u => return (joinPointers t u).getD t
    | none => return t

/-- What the call passes for the parameters `params`: each argument's type,
place and access. What the callee takes over is gone when the call is done
(`consumedRoot`). -/
def passedArgs (prog : Program) (env : OriginEnv) : List Param → List Expr → List PassedOrigin
  | prm :: prms, a :: args =>
    let l := match a with
      | .transfer p => placeAt prog env p
      | a => exprAt prog env a
    let t := match l with
      | some l => some l.ty
      | none => exprTyAt prog env a
    let places := if prm.conv == .owned || prm.conv == .deinit then [⟨consumedRoot, []⟩]
      else (l.map (·.origin.places)).getD []
    ⟨prm.name, t.getD .unknown, places, passedKind prm.conv l⟩ ::
      passedArgs prog env prms args
  | _, _ => []
end
/-- The signature `sig` as the call that passes `args`, and `self` as its
receiver, meets it (`substOrigins`). -/
def Signature.settled (prog : Program) (env : OriginEnv) (sig : Signature) (self : Option Place)
    (args : List Expr) : Signature :=
  if !(holdsPointer sig.result || sig.params.any (holdsPointer ·.ty)) then sig else
  let recv := match sig.self, self.bind (placeAt prog env) with
    | some s, some l => [⟨s.name, l.ty, l.owned.origin.places, passedKind s.conv (some l)⟩]
    | _, _ => []
  let passed := recv ++ passedArgs prog env sig.params args
  let subst := substOrigins sig.allParams passed
  { sig with params := sig.params.map (fun p => { p with ty := subst p.ty }), result := subst sig.result }

/-- What the origin part `p`, as a program writes it, names: a place, or
the origin of a pointer or of an origin parameter. -/
def _root_.MojoGrimoire.Core.OriginPart.resolve (prog : Program) (env : OriginEnv) (p : OriginPart) : Option Located :=
  if isOpenRoot p.root then none else
  (env p.root).bind fun l => p.steps.foldlM (init := l) fun l s => match s with
    | .field f => (fieldOf prog l.ty f).toOption.map (l.below s)
    | .index => l.element
    | .pointee | .origin => if isPointer l.ty then l.element else none
    | .element => match l.ty with
      | .list t => some (l.below s t)
      | _ => none

/-- The type `t`, as a program writes it, with every origin in it resolved
(`OriginPart.resolve`). One that names no place in scope stays as it is. -/
def resolveOrigins (prog : Program) (env : OriginEnv) (t : Ty) : Ty :=
  if !holdsPointer t then t else
  mapOrigins (fun k o =>
    match o with
    | .parts ps =>
      match ps.mapM (·.resolve prog env) with
      | some (l :: ls) =>
        let l := ls.foldl Located.join l
        (if k == .inferred then l.kind else k, l.origin)
      | _ => (k, o)
    | o => (k, o)) t

end MojoGrimoire.Check
