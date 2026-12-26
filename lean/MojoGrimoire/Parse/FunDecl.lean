import MojoGrimoire.Check.Binding
import MojoGrimoire.Parse.UnfitBody
import MojoGrimoire.Parse.PointerSyntax
import MojoGrimoire.Parse.Block
import MojoGrimoire.Parse.Decorators
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Core.StaticMethods
import MojoGrimoire.Print.Type

/-!
The parsing of a function's declaration: its name, its type parameters
with their bounds, its parameters with their conventions, `raises`, its
result and its body, a block of `MojoGrimoire.Parse.Block`. A method reads
the same way, with its struct for the type of a receiver written without
one. A parameter or a free function named `_` is a syntax error; a method
may have that name (#406, #770).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of an initializer whose parameters after `out self` are
keyword-only, `ps`: `copyInitName` for the copy initializer, `*, copy: Self`,
`moveInitName` for the move initializer, `*, deinit move: Self` (#1594), and
`__init__` for any other. -/
def keywordInit (selfTy : Option Ty) (ps : List Param) : Name :=
  let own (u : Ty) := selfTy == some u || u == .struct "Self"
  match ps with
  | [⟨.out, "self", _⟩, ⟨.read, "copy", u⟩] => if own u then copyInitName else "__init__"
  | [⟨.out, "self", _⟩, ⟨.deinit, "move", u⟩] => if own u then moveInitName else "__init__"
  | _ => "__init__"

/-- The parameters `ps` of an initializer, or of a destructor, and their markers
`m`, with the one that it makes or destroys, whose convention is `own`, first and
under the name `self`, and what this does to the body: only the name that the
program gives the value is known there (#1599). Another parameter may have the name
`self` then, which it gives up. They stay as they are when no parameter has that
convention, or more than one, or when another has its name. -/
def receiverFirst (own : Conv) (m : Markers) (ps : List Param) : List Param × Markers × (List Stmt → List Stmt) :=
  let same := (ps, m, id)
  match ps.partition (·.conv == own) with
  | ([made], others) =>
    if ps.head? == some made && made.name == "self" || others.any (·.name == made.name) then same else
    let kept (x : Name) : Name := if x == "self" then "self__name" else x
    let place := (ps.findIdx? (·.conv == own)).getD 0
    -- A marker that stood before the parameter counts it now.
    let moved (k : Nat) : Nat := if k ≤ place then k + 1 else k
    let renamed := (made.name, "self") :: others.map (fun p => (p.name, kept p.name)) ++ [("self", "self__name")]
    ({ made with name := "self" } :: others.map (fun p => { p with name := kept p.name }),
      { m with slash := m.slash.map moved, star := m.star.map moved }, fun body => (Stmt.blockUnshadow [renamed] 0 (fun x _ => x) body).1)
  | _ => same

/-- Takes the origin parameters, `[o: Origin]`, from the parameters in
brackets `ps`, and records what a pointer with each may do
(`PState.originParams`, #1822). A call gives them by the places and the
pointers that it passes. The parameter `m` of
`[m: Bool, //, o: Origin[mut=m]]` goes with them. -/
def takeOrigins (ps : List CtParam) : P (List CtParam) := do
  let bound (p : CtParam) : Option (PointerKind × Option Name) :=
    if p.default.isSome then none
    else if p.ty == .unknown then (originBound? p.name p.bounds).map (·, none) else mutBound? p.name p.ty
  let muts := ps.filterMap fun p => (bound p).bind (·.2)
  modify fun s => { s with originParams := (ps.filterMap fun p => (bound p).map (p.name, ·.1)) ++ s.ownOrigins }
  pure (ps.filter fun p => (bound p).isNone && !(muts.contains p.name && p.bounds == ["Bool"]))

/-- The origin `os` of a function's result, in full. A reference to what is
passed for a parameter with an origin of its own, among `refs`, is one to any
place of that origin. A parameter whose origin is a part of the rest is a part
of it too (#1822). -/
def withShared (refs : List (Name × List OriginPart)) (os : List OriginPart) : List OriginPart :=
  let os := (os.flatMap fun o =>
    let given := ((refs.lookup o.root).getD []).filter (!isOpenRoot ·.root)
    (if o.bare.steps.isEmpty && !given.isEmpty then [] else [o]) ++
      given.map fun p => { p with steps := p.steps ++ o.steps }).eraseDups
  os ++ (refs.filterMap fun (x, ps) =>
    if os.any (·.root == x) || ps.isEmpty then none else do
      let within ← ps.mapM fun p => os.find? fun o => p.within o
      let access := (within.findSome? (·.canChange?)).toList.map .mut
      return ⟨x, access⟩)

mutual
/-- The places that the pointers in the type `t` name, as a program writes it:
also those in the arguments of a type of tuples or of optional values. -/
def writtenParts : Ty → List OriginPart
  | .fn ps _ _ => FnParams.writtenParts ps
  | .list t | .array t _ => writtenParts t
  | t => Check.originParts t

/-- The places that the pointers in the types of `ps` name (`writtenParts`). -/
def FnParams.writtenParts : FnParams → List OriginPart
  | .nil => []
  | .cons _ _ t ps => writtenParts t ++ FnParams.writtenParts ps
end

/-- The parameters among `ps` with each origin parameter, from their origins
`refs`, for the origin parameters that no pointer among `ps` has
(`PState.sharedParams`). -/
def sharedParams (refs : List (Name × List OriginPart)) (ps : List Param) : List (Name × List Name) :=
  let pointed := ps.flatMap fun p => (writtenParts p.ty).map (·.root)
  let roots := ((refs.flatMap (·.2)).map (·.root)).eraseDups.filter fun o => isOpenRoot o && !pointed.contains o
  roots.filterMap fun o => (originName? o).map fun x =>
    (x, (refs.filter (·.2.any (·.root == o))).map (·.1))

/-- The type `t` with each origin parameter among `shared` as the places of the
parameters that have it. -/
def withPlaces (shared : List (Name × List Name)) (t : Ty) : Ty :=
  Check.mapOrigins (fun k o => match o with
    | .parts [⟨x, []⟩] => match (originName? x).bind (shared.lookup ·) with
      | some ps => (if k matches .same _ then .inferred else k, .parts (ps.map (⟨·, []⟩)))
      | none => (k, o)
    | o => (k, o)) t

/-- The type `t` of the `self` that an initializer makes, where the struct has the origin parameters `own`:
what is given for `[o: MutOrigin]` can be changed. -/
def madeOrigins (own : List (Name × PointerKind)) : Ty → Ty
  | .struct s =>
    let (b, os) := heldParts s
    .struct (heldName b (os.zipIdx.map fun ((k, o), i) => (if (own[i]?).any (·.2 == .changing) then .changing else k, o)))
  | t => t

/-- Reads the effects of a function, `raises` with the type of the errors, when it
is written, and `abi("…")` (`effects`), whose decorator stands for a value that is
computed (`abiDecorator`). It says too whether `raises` is written. -/
def raising (fuel : Nat) : P (Raising × List Decorator) := do
  let (_, effect, error, abi) ← effects false (value := some (expr fuel)) do
    match ← peek with
    | some (.sym "->") | some (.sym ":") | some (.sym "{") | some (.ident "where") | some (.ident "raises") | some .newline | none =>
      pure none
    | some (.ident "abi") => if (← peek2) == some (.sym "(") then pure none else some <$> annotation fuel
    | _ => some <$> annotation fuel
  let raises : Raising := match effect, error with
    | .mayRaise, some t => .error t
    | effect, _ => .ofEffect effect
  let mark := if raises.written then [DecoratorArg.level "raises"] else []
  pure (raises, abi.toList.map fun e => { name := abiDecorator, args := some (.value e :: mark) })

/-- Reads a function, from its `def`, with the type of `self` for a
method, and records it with the lines where its statements start, and with
the struct it belongs to, the line of its `def` and whether it declares
`raises`. A function or a method may take type parameters, which it
leaves in the parser's state (`PState.typeParams`), or other parameters in
brackets and claims, which go to `PState.signatures`, and the default
values and the markers of its parameters go to `PState.defaults` and
`PState.markers`, and its decorators `ds` to `PState.decorators`. -/
def funDecl (selfTy : Option Ty) (fuel : Nat) (ds : List Decorator := []) : P FunDecl := do
  modify fun s =>
    { s with lines := [], nextRef := 0, typeParams := [], paramDefaults := [], paramCount := 0,
             paramMarkers := {} }
  let line ← curLine
  let f ← if selfTy.isSome then memberName else nonDiscardName
  let ctps ← if ← acceptSym "[" then do pure (markInferred (← ctParams fuel .either)) else pure []
  let ctps ← takeOrigins ctps
  if let some tps := plainTypeParams? ctps then modify fun s => { s with typeParams := tps }
  expectSym "("
  -- `__new__` has no receiver, so a `self` of it needs a type, as any parameter does.
  let ps ← params expr annotation (if f == "__new__" then none else selfTy) (f == "__init__") fuel true
  -- What prints a value gives it a writer of the library, whose type stays unknown.
  let toks := (← get).toks
  let body := if selfTy.isSome && ["write_to", "write_repr_to"].contains f then [] else bodyTokens 0 toks
  let given := (← get).typeParams
  let (ps, tps) := writerParams (← get).imports ps given body
  if tps.length < given.length && body.isEmpty then
    let inside := (bodyTokens 0 toks).length
    modify fun s => { s with toks := writersInside (given.map (·.1)) (toks.take inside) ++ toks.drop inside }
  modify fun s => { s with typeParams := tps }
  let m := (← get).paramMarkers
  let shared := sharedParams m.refs (ps.filter (·.conv != .out))
  modify fun s => { s with sharedParams := shared }
  let own := (← get).ownOrigins
  let ps := ps.map fun p => if p.conv != .out then p else
    { p with ty := withPlaces shared (if p.name == "self" then madeOrigins own p.ty else p.ty) }
  let named := (m.refs.flatMap (·.2) ++ ps.flatMap (writtenParts ·.ty)).map (·.root)
  unless ps.any (·.ty matches .listIter _ (.view _)) do
    for (o, _) in (← get).originParams do
      unless named.contains (openRoot o) || (← get).ownOrigins.any (·.1 == o) do fail s!"the origin parameter `{o}`, which no parameter has"
  let names := ps.map (bareName ·.name)
  let (ps, m, inBody) := match selfTy, f with
    | some _, "__init__" => receiverFirst .out m ps
    | some _, "__deinit__" | some _, "__del__" => receiverFirst .deinit m ps
    | _, _ => (ps, m, id)
  let f := if f == "__init__" && m == { star := some 1 } then keywordInit selfTy ps else f
  let (raises, convention) ← raising fuel
  let ds := ds ++ convention
  let arrow ← acceptSym "->"
  let (origin, result) ← if arrow then
      let origin ← if ← acceptKw "ref" then
          expectSym "["
          pure (some (← writtenOrigin (expr fuel) (ps.filterMap fun p => if p.ty matches .listIter _ (.view _) then some p.name else none) fuel))
        else pure none
      -- A result starting with `lambda:` requires an expression after
      -- the colon. Report the first token of that expression (#1012).
      if (← atKw "lambda") && (← peek2) == some (.sym ":") then
        let _ ← next
        let _ ← next
        if (← peek) == some .newline then
          let _ ← next
        fail "expected a lambda body"
      modify fun s => { s with viewOrigin := none }
      let t ← withLocals names (annotation fuel)
      -- The result of a function that returns a view has the origin that
      -- its type names (#1225).
      let viewOrigin := (← get).viewOrigin
      pure (if (t matches .listIter _ (.view _)) && origin.isNone then viewOrigin.map (·.map (⟨·, []⟩)) else origin, t)
    else pure (none, .noneType)
  if ps.countP (·.conv == .out) > 1 then
    fail "function may not have multiple 'out' arguments"
  if arrow && ps.any (·.conv == .out) then
    fail "functions must not declare both an 'out' argument and a return type"
  let claims ← ctClaims fuel
  let owner := match selfTy with
    | some (.struct s) => some (heldStruct s)
    | _ => none
  let earlier := (← get).declared.countP fun d => d.owner == owner && d.decl.name == f
  if (plainTypeParams? ctps).isNone || !claims.isEmpty then
    modify fun s => { s with typeParams := [] }
    addSignature (signatureKey owner f earlier) { params := ctps, claims }
  -- Outside a trait, whether the body is `...` matters only here.
  let dots := (← get).ellipsis
  if dots.isNone then modify fun s => { s with ellipsis := some false }
  let body := inBody (← withLocals names (block true fuel))
  let ds := markUnfit ds body ((← get).ellipsis == some true)
  if dots.isNone then modify fun s => { s with ellipsis := none }
  modify fun s => { s with sharedParams := [] }
  let fd : FunDecl := ⟨f, ps, result, body, origin.map (withShared m.refs), raises⟩
  let d : Declared := { owner, line, decl := fd, raises, markers := m }
  let key := overloadName (owner.elim f (· ++ "." ++ f)) earlier
  modify fun s => { s with bodies := (d, s.lines.reverse) :: s.bodies,
                           declared := d :: s.declared }
  let values := (← get).paramDefaults
  unless values.isEmpty do modify fun s => { s with defaults := s.defaults ++ [(key, values)] }
  unless ds.isEmpty do
    let key := if f == "__del__" then owner.elim f (· ++ ".__deinit__") else key
    modify fun s => { s with decorators := s.decorators ++ [(key, ds)] }
  unless m == {} || f == copyInitName || f == moveInitName do
    modify fun s => { s with markers := s.markers ++ [(key, m)] }
  pure fd

/-- Records that the method just read is static. -/
def markStatic : P Unit :=
  modify fun s => { s with
    declared := s.declared.modifyHead ({ · with static := true })
    bodies := s.bodies.modifyHead fun (d, ls) => ({ d with static := true }, ls) }

/-- Records `@implicit` as a decorator of the method just read, which cannot have it: an error
of its declaration, `invalidDecorator`. -/
def misplaceImplicit : P Unit := modify fun s => match s.declared with
  | [] => s
  | d :: ds =>
    let same := ds.countP fun e => e.owner == d.owner && e.decl.name == d.decl.name
    let key := overloadName (d.owner.elim d.decl.name (· ++ "." ++ d.decl.name)) same
    let given := (s.decorators.lookup key).getD []
    { s with decorators := s.decorators.filter (·.1 != key) ++ [(key, given ++ [{ name := "implicit" }])] }

/-- Whether the method `fd`, just read, can have `@implicit`: it is an `__init__` that one
positional argument can call. Some parameter takes one, `*xs` among them, and any other has a
default value or takes any number of arguments (#1917). -/
def takesImplicit (fd : FunDecl) : P Bool := do
  unless fd.name == "__init__" do return false
  let st ← get
  let ps := formals ((st.declared.head?.map (·.markers)).getD {}) st.paramDefaults fd.params
  let required := ps.filter fun p => p.default.isNone && !(p.kind matches .variadic | .keywords)
  pure (ps.any (!·.kind matches .keyword | .keywords) && required.length ≤ 1 && required.all (·.kind != .keyword))

/-- Whether the method `fd`, just read, is a conversion: it has `@implicit`, as `implicit` says,
and can have it (`takesImplicit`). Rejects `@implicit` on any other method. -/
def checkImplicit (implicit : Bool) (fd : FunDecl) : P Bool := do
  if !implicit then return false
  if ← takesImplicit fd then return true
  misplaceImplicit
  return false

end MojoGrimoire.Parse
