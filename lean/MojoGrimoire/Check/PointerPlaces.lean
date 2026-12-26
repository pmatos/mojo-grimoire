import MojoGrimoire.Check.WrittenOrigins
import MojoGrimoire.Check.Env
import MojoGrimoire.Check.PointerMethods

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
  -- What a list of views of a text shows is the text, as each of them does.
  | .list t => some (if isTextSpan t then { l with ty := t } else l.below .element t)
  | .array t _ => some { l with ty := t }
  | .listIter t (.pointer k o) => some ⟨t, o, k⟩
  | .listIter t (.held k o) => some ⟨heldViewTy t, o, k⟩
  | .listIter t _ => some { l with ty := t }
  | _ => none

/-- What a view of the type `t` of the place `l` shows: its elements, or the bytes
of a text. A view of a text as a text has the origin of the text itself (#1820). -/
def Located.shown (l : Located) (t : Ty) : Located :=
  if l.ty == .string && !isTextSpan t then l.below .element (.num (.int .uint8)) else l.element.getD l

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
the parts `os` of the parameters, or what the pointers passed for them point to,
when it passes `passed`. -/
def referred (sig : Signature) (os : List OriginPart) (passed : List PassedOrigin) : Option Located :=
  let t := substOrigins sig.allParams passed sig.result
  let opened := passed.flatMap fun a =>
    ((sig.allParams.find? (·.name == a.name)).map fun p => bindOpen p.ty a.ty).getD []
  let located (o : OriginPart) : Option Located := do
    let (q, k) ← match opened.lookup o.root, passed.find? (·.name == o.root) with
      | some r, _ => some r
      | none, some a => some (a.origin, a.kind)
      | none, none => none
    return ⟨t, q.below o.bare.steps,
      if o.canChange? == some false then .reading else k⟩
  match os.filterMap located with
  | [] => if (originRoots os).any untrackedResults.contains then
      some ⟨t, .untracked, if readsUntracked (originRoots os) then .reading else .changing⟩ else none
  | l :: ls =>
    let l := ls.foldl .join l
    some (if (originRoots os).contains sharedOrigin then { l with kind := .changing } else l)

/-- The type of the part of a value of the type `t` to which `steps` lead. -/
def partAt (prog : Program) (t : Ty) : List OriginStep → Option Ty
  | [] => some t
  | .field f :: steps => do partAt prog (← (fieldOf prog t f).toOption) steps
  | .element :: steps => match t with
    | .list u | .array u _ => partAt prog u steps
    | _ => none
  | _ => none

/-- What the name of the part starts with that the name of a loop over a list stands for (`ShapeStep.part`). -/
def eachPart : Name := "$each "

/-- The step to the bytes of the text to which `steps` lead from the variable with the type `t`: to its elements,
or, when the name of a loop stands for an element of the list that they lead to, to a part of that list that
no element of it is, so that a new value of an element ends no view of the bytes (#1820). -/
def bytesStep (prog : Program) (t : Option Ty) (steps : List OriginStep) : OriginStep :=
  match t.bind (partAt prog · steps) with
  | some (.list .string) => .field bytesMethod
  | _ => .element

/-- The view of the type `t` that an operation on the text `a` gives: of the bytes of
a `String`, or of what a view shows, and of memory that never ends when no
place holds the text, which a literal does not need. A view of a text
or a text for C may only read, and one of the bytes of a `String` that may change does what the text allows. -/
def _root_.MojoGrimoire.Check.PassedOrigin.viewed (prog : Program) (env : OriginEnv) (a : PassedOrigin) (t : Ty) : Located :=
  let origin : PointerOrigin := if a.places.isEmpty then .static
    else .of (if isView a.ty then a.places else a.places.map fun p =>
      { p with steps := p.steps ++ [bytesStep prog ((env p.root).map (·.ty)) p.steps] })
  ⟨t, origin, if isTextSpan t || isForeignText t || a.places.isEmpty then .reading else a.kind⟩

/-- The receiver `l` of a method with a result of the type `t`. Where `t` is that of a
pointer, or of a view whose type names its origin, and `l` is a view of a text, a part that
is a `String` stands for its bytes (#1822). -/
def Located.givenTo (prog : Program) (env : OriginEnv) (l : Located) (t : Ty) : Located :=
  let l := l.owned
  if !(isTextSpan l.ty && t matches .listIter _ (.held ..) | .listIter _ (.pointer ..)) && l.ty != .list textSpan then l else
  { l with origin := match l.origin with
    | .parts ps => .parts (ps.map fun q =>
        if ((env q.root).bind fun v => partAt prog v.ty q.steps) == some .string then { q with steps := q.steps ++ [.element] } else q)
    | o => o }

/-- The type of the place `l` as the argument for a `ref` or `mut` parameter `prm` whose type
is that of a view with an origin of its own, as a generic function has it: the type of a
view in a variable names the origin of the view there (#1225). -/
def Located.passedTy (prog : Program) (env : OriginEnv) (prm : Param) (l : Located) : Ty :=
  if !isHeldView prm.ty || !(prm.conv == .ref || prm.conv == .mutable) then l.ty else
  match heldFrom? l.ty viewHeld with
  | some u =>
    let sig := viewHeldSig u
    substOrigins sig.allParams
      [⟨"self", l.ty, (l.givenTo prog env sig.result).origin, passedKind .ref (some l)⟩] sig.result
  | none => l.ty

mutual
/-- The place `p`, if its type is known. -/
def placeAt (prog : Program) (env : OriginEnv) : Place → Option Located
  | .var x => env x
  | .field p f => do
    let l ← placeAt prog env p
    let t ← (fieldOf prog l.ty f).toOption
    return if (loopedOver? (.field p f)).isSome then { l with ty := t } else l.below (.field f) t
  | .index p i => do
    let l ← placeAt prog env p
    -- The name of a `for ref` over a list or a dictionary has its origin.
    match l.ty with
    | .list t => if (loopedOver? (.index p i)).isSome then return { l with ty := t, origin := l.origin.withoutEntries }
    | _ => pure ()
    l.element
  | .transferred p => placeAt prog env p
  | .deref x e => (env x).filter (!·.origin.places.isEmpty) <|> exprAt prog env e <|> env x <|> do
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
    if (stringOp f).isSome && isView sig.result then return ← passed.head?.map (·.viewed prog env sig.result)
    let l ← referred sig os passed
    -- A view of the bytes of a text shows them, as one of a list shows its elements.
    let whole := passed.any fun a => (originRoots os).contains a.name && a.ty == .string
    return if isView sig.result && whole && !isTextSpan sig.result then l.below .element sig.result else l
  | .method p m args => do
    let l ← placeAt prog env p
    let sig ← (methodSig prog l.ty m args.length).toOption
    let os ← sig.origin
    if isPointer l.ty && pointeeMethod m then return { (← l.element) with ty := sig.result }
    if let (true, .list (.listIter _ (.held k o))) := (m == heldShown, l.ty) then return ⟨sig.result, o, k⟩
    if isIterator sig.result then
      let shown := if isView sig.result && !isIterator l.ty then l.shown sig.result else l
      return { shown with ty := sig.result, kind := if sig.result matches .listIter _ (.view .reading) then .reading else shown.kind }
    let self ← sig.self
    let given := l.held prog
    let passed := ⟨self.name, l.ty, given.origin, passedKind self.conv (some l)⟩ ::
      passedArgs prog env sig.params args
    referred sig os passed
  -- A list of the views that a call gives shows what they do (#1820).
  | .listInit t args => match passedArgs prog env [⟨.read, "views", .list t⟩] args, args with
    | [a], [.call ..] => if isTextSpan t && !a.places.isEmpty then some ⟨.list t, a.origin, .reading⟩ else none
    | _, _ => none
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
    return substOrigins sig.allParams (⟨self.name, l.ty, (l.givenTo prog env sig.result).origin, passedKind self.conv (some l)⟩ ::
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
      | some l => some (l.passedTy prog env prm)
      | none => exprTyAt prog env a
    let origin := if prm.conv == .owned || prm.conv == .deinit then .parts [⟨consumedRoot, []⟩]
      else (l.map (·.origin)).getD (.parts [])
    ⟨prm.name, t.getD .unknown, origin, passedKind prm.conv l⟩ ::
      passedArgs prog env prms args
  | _, _ => []
end

/-- The type of the argument `a` for the parameter `prm` (`Located.passedTy`). -/
def argTyAt (prog : Program) (env : OriginEnv) (prm : Param) (a : Expr) : Option Ty :=
  match a with
  | .place p => ((placeAt prog env p).map (·.passedTy prog env prm)).orElse fun _ => exprTyAt prog env a
  | _ => exprTyAt prog env a

/-- The arguments `passed` as the types of the parameters `params` meet them. Only a `ref` parameter stands for a
place of the caller there. The origin of any other is its own, which no pointer of the caller has. The receiver of a
method of a list, a pointer or a view is the caller's place. -/
def ownOrigins (params : List Param) (passed : List PassedOrigin) : List PassedOrigin :=
  passed.map fun a =>
    if params.any fun p => p.name == a.name && p.conv != .ref && (p.name != "self" || a.ty matches .struct _) then
      { a with origin := .parts [⟨"$param " ++ a.name, []⟩] } else a

/-- The signature `sig` as the call that passes `args`, and `self` as its
receiver, meets it (`substOrigins`). -/
def Signature.settled (prog : Program) (env : OriginEnv) (sig : Signature) (self : Option Place)
    (args : List Expr) : Signature :=
  if !(holdsPointer sig.result || sig.params.any (holdsPointer ·.ty)) then sig else
  let recv := match sig.self, self.bind (placeAt prog env) with
    | some s, some l => [⟨s.name, l.ty, (l.givenTo prog env sig.result).origin, passedKind s.conv (some l)⟩]
    | _, _ => []
  let passed := recv ++ passedArgs prog env sig.params args
  let own := substOrigins sig.allParams (ownOrigins sig.allParams passed)
  { sig with
    params := sig.params.map (fun p => { p with ty := own p.ty })
    result := substOrigins sig.allParams passed sig.result }

/-- What the reference names that the method `m` of a struct, by default `__getitem__`, returns when it is called on the
place `l`, such as that of the owner of a value or of a dictionary. -/
def Located.got (prog : Program) (l : Located) (m : Name := "__getitem__") : Option Located := do
  let sig ← (methodSig prog l.ty m 1).toOption
  referred sig (← sig.origin) [⟨(← sig.self).name, l.ty, (l.held prog).origin, passedKind .ref (some l)⟩]

/-- What `p[]` gives for the place `l`, as an origin names it: the target of a pointer, or what the
owner of a value gives (`Located.got`). -/
def Located.pointee (prog : Program) (l : Located) : Option Located :=
  if isPointer l.ty then l.element else (getterForm prog l.ty []).toOption.bind (l.got prog ·.name)

/-- What the subscript `l[i]` gives, as an origin names it, where `env` holds the names in scope. -/
def Located.subscript (prog : Program) (env : OriginEnv) (l : Located) (i : IndexExpr) : Option Located :=
  let scope : IndexScope := fun x => (env x).map fun v => (v.ty, v.kind == .changing)
  match subscripted prog scope l.ty i with
  | .error _ => none
  | .ok (.part n t) => some (l.below (.field (toString n)) t)
  | .ok (.got m _) => l.got prog m
  | .ok (.element _) => l.element

/-- What the origin part `p`, as a program writes it, names: a place, or
the origin of a pointer or of an origin parameter. -/
def _root_.MojoGrimoire.Core.OriginPart.resolve (prog : Program) (env : OriginEnv) (p : OriginPart) : Option Located :=
  if isOpenRoot p.root then none else
  (env p.root).bind fun l => p.steps.foldlM (init := l) fun l s => match s with
    | .field f => (fieldOf prog l.ty f).toOption.map (l.below s)
    | .index => l.subscript prog env (.number "0")
    | .indexBy i => l.subscript prog env i
    | .origin => if isPointer l.ty then l.element else if isView l.ty then some l else none
    | .pointee => l.pointee prog
    | .mut can => some { l with kind := if can then l.kind else .reading }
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
