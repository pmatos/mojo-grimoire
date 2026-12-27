import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.Program

/-!
How the arguments of a call fill the parameters of its callee (#1740).

A parameter is positional-only before a `/`, keyword-only after a `*`, and
regular otherwise. The positional arguments fill the positional-only and
the regular parameters from the left. Each keyword fills the parameter of
its name, unless that one is positional-only or filled already. A
parameter left over takes its default value, wherever it stands.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The parameters `ps` of a declaration with the markers `m` and the
default values `ds`, as a call sees them. An `out` parameter, the result,
is none of them. -/
def formals (m : Markers) (ds : List (Name × Expr)) (ps : List Param) : List Formal :=
  ps.zipIdx.filterMap fun (p, i) =>
    if p.conv == .out then none else
      some ⟨p.name, if (keywordsOf? p.name).isSome || m.keywords.isSome && i + 1 == ps.length then .keywords
        else if isPack p.name then .variadic else if m.slash.any (i < ·) then .positional
        else if m.keywordOnly i then .keyword else .regular, ds.lookup p.name⟩

/-- The parameters `ps`, each beside what a call sees of it, for a call whose
arguments have the names `names`: in the place of `*xs` stands one for each
argument that it takes, as many as are left when the parameters before it have
theirs (#1917). -/
def spreadFormals (names : List (Option Name)) (ps : List (Param × Formal)) : List (Param × Formal) :=
  ps.zipIdx.flatMap fun ((p, f), i) =>
    if f.kind != .variadic then [(p, f)] else
      (List.range (names.countP (·.isNone) - i)).map fun j =>
        let x := packCopy ((packOf? p.name).getD (p.name.dropEnd 2).toString) j
        ({ p with name := x }, ⟨x, .positional, none⟩)

/-- The names among `names`, those of the arguments of a call, that none of the
parameters `ps` takes, which are for `**k` (#1917): also that of a parameter that an
argument given by position fills. -/
def spareKeywords (ps : List Formal) (names : List (Option Name)) : List Name :=
  let n := names.countP (·.isNone)
  let slots := ps.filter fun f => f.kind != .keyword && f.kind != .keywords
  let filled := (slots.take n).map (·.name)
  names.filterMap fun x? => x?.filter fun x =>
    x != keywordsMark && (filled.contains x || !ps.any fun f => f.name == x && f.kind != .positional && f.kind != .keywords)

/-- The parameters `ps` as in `spreadFormals`, for a call whose arguments have the
names `names`, with one for each of these that `**k: X` takes in its place
(`spareKeywords`), or, for the argument `**e`, one that takes it alone. -/
def spreadKeywords (names : List (Option Name)) (ps : List (Param × Formal)) : List (Param × Formal) :=
  match ps.getLast? with
  | some (p, ⟨k, .keywords, _⟩) =>
    let spare := spareKeywords (ps.map (·.2)) names
    let named := ps.dropLast.map fun (q, f) => (q, if spare.contains f.name then { f with kind := .positional } else f)
    if spare.isEmpty then
      if names.contains (some keywordsMark) then named ++ [(p, ⟨keywordsMark, .keyword, none⟩)] else named
    else named ++ spare.map fun x => ({ p with name := keywordSlot (bareName k) x }, ⟨x, .keyword, none⟩)
  | _ => ps

/-- Which argument of a call fills each of the parameters `ps`, in their
order, by its place in the text; none for a parameter that takes its
default value. `names` gives, for each argument in the order of the text,
the name it is given by, if any. When the arguments do not bind, the
reason is the first that holds: a parameter with no default value is not
filled, the first in the order of the declaration; a positional argument
has no parameter; or a keyword fills none, the first in the text. The argument
`**e` is only for a parameter `**k`, and no value in it fills another. -/
def bindArgs (ps : List Formal) (names : List (Option Name)) :
    Except Misbinding (List (Option Nat)) := do
  let args := names.zipIdx
  let positional := args.filterMap fun (n, i) => if n.isNone then some i else none
  let slots := ps.zipIdx.filterMap fun (p, j) => if p.kind == .keyword then none else some j
  let filled := ps.zipIdx.map fun (p, j) =>
    ((slots.idxOf? j).bind (positional[·]?)) <|>
      if p.kind == .positional then none
      else args.findSome? fun (n, i) => if n == some (keywordName p.name) then some i else none
  if let some (p, _) := (ps.zip filled).find? fun (p, i) => i.isNone && p.default.isNone then
    throw (if names.contains (some keywordsMark) then .unpack else .missing (keywordName p.name))
  if positional.length > slots.length then throw .extra
  if let some x := args.findSome? fun (n, i) => n.filter fun _ => !filled.contains (some i) then
    throw (if x == keywordsMark then .unpack else .unexpected x)
  pure filled

end MojoGrimoire.Check
