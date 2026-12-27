import MojoGrimoire.Parse.Counters
import MojoGrimoire.Parse.Deques
import MojoGrimoire.Parse.Range
import MojoGrimoire.Parse.Loops

/-!
Loops over dictionaries and sets (#1770), and over deques and linked lists (#2061).

A loop visits the pairs in the order in which their keys were first stored,
or backwards for `reversed`. Over a place it borrows the collection, and
the loop variable is a reference into it: to a key, to a value or to a whole
pair. Over a value or a transfer it owns the collection and moves the keys
or elements out, one before each round. The place is found once, before the
first round, so a call in it runs once (`TyEnv.holdPlace`).

A collection of values that cannot be copied has no such loop. For the values of a type
parameter only `values` and `reversed` say so before the loop runs.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What a loop over a dictionary visits: its keys, its values or its pairs. -/
inductive DictPart where
  | keys
  | values
  | items
  deriving DecidableEq, Repr

/-- The part of a dictionary that its method `m` visits. -/
def DictPart.ofMethod? (m : Name) : Option DictPart :=
  match m with
  | "keys" => some .keys
  | "values" => some .values
  | "items" => some .items
  | _ => none

/-- Whether a program with type parameters visits a part of a dictionary, as in
`for v in d.values()`. The types of the pairs of a dictionary of a type parameter
are those of an instance (#1770). -/
def visitsOpenPairs (prog : Program) (toks : List Token) : Bool :=
  let isPart (m : Name) := m == "take_items" || (DictPart.ofMethod? m).isSome
  let rec visits : List Tok → Bool
    | .sym "." :: .ident m :: .sym "(" :: .sym ")" :: rest => isPart m || visits rest
    | _ :: rest => visits rest
    | [] => false
  !prog.generics.isEmpty && toks.any (fun t => t.tok == .ident "Dict" || t.tok == .ident "Counter") && visits (toks.map (·.tok))

/-- A loop over a dictionary or a set: the collection, what is visited of a
dictionary, and whether backwards. The method `take_items` moves the pairs
out of the dictionary, one before each round, and leaves the others there
when the loop ends early. -/
structure DictTraversal where
  source : Expr
  part : DictPart := .keys
  back : Bool := false
  takes : Bool := false

/-- The traversal of a collection that the iterable `e` of a loop names. The
keys go backwards in `reversed(d)`, but `reversed(d.keys())` is an error. -/
def dictTraversal? : Expr → DictTraversal
  | .call "reversed" [.method p "keys" []] =>
    ⟨.call "reversed" [.method p "keys" []], .keys, false, false⟩
  | .call "reversed" [e] => match dictTraversal? e with
    | ⟨source, part, false, false⟩ => ⟨source, part, true, false⟩
    | _ => ⟨.call "reversed" [e], .keys, false, false⟩
  | .method p m [] =>
    if m == "take_items" then ⟨.place p, .items, false, true⟩
    else match DictPart.ofMethod? m with
      | some part => ⟨.place p, part, false, false⟩
      | none => ⟨.method p m [], .keys, false, false⟩
  | e => ⟨e, .keys, false, false⟩

/-- The type of the elements that a loop visits of the collection of the type
`t`, and the field of a pair that holds one, if any. -/
def visited? (prog : Program) (t : Ty) (part : DictPart) : Option (Ty × Option Name) := do
  if let some u := setType? prog t then
    guard (part == .keys)
    return (u, none)
  if let some u := sequenceType? prog t then
    guard (part == .keys)
    return (u, none)
  let (k, v) ← dictTypes? prog t <|> (counterKey? prog t).map (·, .int)
  let .list entry ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  let entry := match t with
    | .struct s => openedTy s entry
    | _ => entry
  pure (match part with
    | .keys => (k, some "key")
    | .values => (v, some "value")
    | .items => (entry, none))

/-- The loop over the borrowed collection `p` of the type `t`, which visits
`elem`, the field `field` of each pair. Each round finds the next element by
its position, among those that the table orders if the collection is `tabled`. The name `x`
stands for a place in the collection (`TyEnv.located`), which it may change if it is `free`. The hidden
reference to the pairs comes first: it may end other references into the collection
(`MojoGrimoire.Check.startVisit`). -/
def TyEnv.borrowedDictLoop (env : TyEnv) (prog : Program) (x : Name) (p : Place) (elem : Ty)
    (field : Option Name) (back tabled : Bool) (b : LoopBinding) : ForLoop :=
  let cursor := "$cursor" ++ toString env.vars.length
  let entries := Place.field p entriesField
  let n := Expr.call "len" [.place entries]
  let (bounds, form) := if back then
      ([.binary .sub n (.int 1), .int (-1), .int (-1)], RangeForm.strided)
    else ([n], RangeForm.zero)
  let range := (RangeType.mk form .int).ty
  let outer := env.push cursor range
  let next := Expr.call rangeNext [.place (.var cursor)]
  let position := if tabled then .call "$tableAt" [.place (.field p tableField), next] else next
  let entry := Place.index entries position
  let place := match field with
    | some f => Place.field entry f
    | none => entry
  -- A hidden variable that is no reference holds a value of no place, whose parts only a `ref` may read.
  let root := (splitPlace p).1
  let kept := root.startsWith condMark && !env.localRefs.contains root
  let free := b == .ref && env.freePlace prog p && !kept
  let pairs := visitedName ++ toString env.vars.length
  let pair := visitedPair ++ toString env.vars.length
  let read := Expr.method (.var pairs) "$element" [position]
  let next := if x == "_" then [Stmt.discard position]
    else if b == .var then [.decl x elem (some (.place place))]
    else if free then [.refDecl x (.place place)]
    else match field with
      | some f => [.refDecl pair read, .refDecl x (.place (.field (.var pair) f))]
      | none => [.refDecl x read]
  let setup := [Stmt.refDecl pairs (if free || b == .var || x == "_" then .place entries else .method entries "__iter__" [])]
  let inner := if x == "_" then outer else if b == .var then outer.push x elem else
    { outer.push x elem with
      fixed := if free then outer.fixed else x :: outer.fixed
      origins := ((placeAt prog env.located place).map fun l =>
        (x, l.origin, if free then l.kind else .reading)).toList ++ outer.origins
      localRefs := x :: outer.localRefs }
  ⟨setup ++ [.decl cursor range (some (.call "range" bounds))], .call rangeMore [.place (.var cursor)],
    next, inner, outer⟩

/-- The call at the root of the place `p`, if any, with the name it has
there. -/
def callRoot? : Place → Option (Name × Expr)
  | .var _ => none
  | .deref x e => some (x, e)
  | .field p _ | .index p _ | .transferred p => callRoot? p

/-- What a loop over the place `p`, of the type `t`, does before its first
round to find `p`, the place that each round reads, and the variables from
then on. A value that a call gives is kept in a variable that may not
change. -/
def TyEnv.holdPlace (env : TyEnv) (prog : Program) (p : Place) (t : Ty) :
    List Stmt × Place × TyEnv :=
  let nameIn (env : TyEnv) := "$items" ++ toString env.vars.length
  let root := (callRoot? p).filter fun (_, e) => !env.refResult prog e
  let typed := root.bind fun (x, e) =>
    (if p matches .deref .. then some t else env.placeTy prog (.deref x e)).map (e, ·)
  let (setup, p, env) := match typed with
    | some (e, u) =>
      let env' := env.push (nameIn env) u
      ([Stmt.decl (nameIn env) u (some e)], rebase (.var (nameIn env)) p,
        { env' with fixed := nameIn env :: env'.fixed })
    | none => ([], p, env)
  if foundOnce p then
    let env' := env.push (nameIn env) t
    let found := if let .deref _ e := p then e else .place p
    (setup ++ [.refDecl (nameIn env) found], .var (nameIn env),
      if env.freePlace prog p then env' else { env' with fixed := nameIn env :: env'.fixed })
  else (setup, p, env)

/-- The loop over the iterable `source` when it is a dictionary, a set, or
what one of their methods gives to visit. The function `infer` types an
expression. A collection whose elements cannot be copied can only be moved
from. The dictionary of a `**k` keeps its pairs even when the loop owns it. -/
def TyEnv.dictLoop? (env : TyEnv) (prog : Program) (infer : Expr → Expr × Option Ty) (x : Name)
    (source : Expr) (b : LoopBinding) : Option ForLoop := do
  -- A linked list goes backwards only by the name of the method.
  let (source, reversedCall) := match source with
    | .method p "__reversed__" [] => (Expr.call "reversed" [.place p], true)
    | e => (e, false)
  let ⟨source, part, back, takes⟩ := dictTraversal? source
  -- The keys of the dictionary of a `**k` do not go backwards, nor those that `keys` gives.
  let forward : Option Place := match source with
    | .call "reversed" [.method p "keys" []] => some p
    | .place p => if back && part == .keys then some p else none
    | _ => none
  if let some t := forward.bind fun p => (infer (.place p)).2 then
    if isDictTy t && (isKeywordDictTy t || !back) then return ⟨[], .call (noMatchName "reversed") [], [], env, env⟩
  let (source, t) := infer source
  let t ← t
  let (elem, field) ← visited? prog t part
  guard (!back || isDictTy t || isDequeTy t || part == .keys && isSequenceTy t && reversedCall)
  let uncopied := if copyingOf prog t == .none then (Check.heldTypes prog 4 t).filter (copyingOf prog · == .none) else []
  -- `values` and `reversed` ask for values that can be copied, a loop only once it runs.
  if back && part == .keys && !reversedCall && (lacksEvidence prog t "copy" 0 || !uncopied.isEmpty) then
    return ⟨[], .call (noMatchName "reversed") [], [], env, env⟩
  let unproven := part == .values && lacksEvidence prog t "values" 0
  if unproven || part == .values && isDictTy t && !uncopied.isEmpty then
    let e := match source with | .place p => borrowedTransfer (.place p) | e => e
    return ⟨[], .call (unmetCallee unproven "values") [e], [], env, env⟩
  let borrowed (env : TyEnv) (p : Place) : ForLoop :=
    let loop := (env.borrowedDictLoop prog x p elem field back (!isSequenceTy t) b).functions prog t x
    if uncopied.any fun u => !isArchetype prog (typeName u) then
      { loop with setup := .discard (.call (lacking "Copyable") []) :: loop.setup }
    else loop
  let name := "$items" ++ toString env.vars.length
  let taking (outer : TyEnv) (setup : List Stmt) (items : Place) (take : Name) : ForLoop :=
    ⟨setup, .method items "__bool__" [], b.bind x elem (.method items take []),
      if b == .plain then outer.counter x elem else outer.push x elem, outer⟩
  if !(source matches .place _) && !takes && !back && part == .keys && !env.refResult prog source &&
      !isKeywordDictTy t then
    return taking (env.push name t) [.decl name t (some source)] (.var name) "$next"
  let p := if let .place p := source then p else .deref ("$ref" ++ name) source
  -- `take_items` changes the dictionary, which a value may not be: the call says so.
  if takes && (callRoot? p).any (!env.refResult prog ·.2) then
    return taking env [] p "$nextEntry"
  let (setup, p, env) := env.holdPlace prog p t
  let env := setup.foldl (TyEnv.locate prog) env
  let loop := if takes then taking env [] p "$nextEntry" else borrowed env p
  return { loop with setup := setup ++ loop.setup }

end MojoGrimoire.Parse
