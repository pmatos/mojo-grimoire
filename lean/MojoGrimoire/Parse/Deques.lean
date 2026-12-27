import MojoGrimoire.Parse.BitSets
import MojoGrimoire.Parse.DictValues
import MojoGrimoire.Parse.Functions

/-!
Making a deque or a linked list (#2061) from its elements or from a list.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The deque or linked list of the type `t`, of elements of the type `u`,
that `n` arguments make: its elements. -/
def sequenceOf (prog : Program) (env : TyEnv) (t u : Ty) (n : Nat) (typed : List Ty → List TypedArg) : Expr × Option Ty :=
  if n == 0 then (.call (typeName t) [], some t) else
  let rs := typed (List.replicate n u)
  match rs.mapM (argumentFor prog env u) with
  | some es =>
    -- A list owns its elements, so one that is moved is no reference to its place.
    let owned : Expr → Expr
      | .place (.transferred p) => .transfer p
      | e => e
    (.call (methodCallee (typeName t) "$of") [.list (.list u) (es.map owned)], some t)
  | none =>
    if rs.any (·.2.isNone) then (.list t (rs.map (·.1)), some t)
    else (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map (borrowedTransfer ·.1)), some t)

/-- `Deque(x, y)` and `LinkedList(x, y)`, whose first argument gives the type of
the elements, `Deque(elements=xs)`, whose list does, and
`BitSet[n](resized_from=b)`, which reads the entries of `b`. A capacity that is no
`Int`, or another argument by keyword that does not have its type, fits no
initializer. Nor does any argument by keyword where the elements cannot be destroyed (#2051). -/
def sequenceCall? (prog : Program) (env : TyEnv) (f : Name) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) := do
  if f == dequeCall || f == linkedListCall then
    let (e, u) ← (typed []).head?
    let u ← materialized e u
    let t := Ty.struct (appliedName (f.drop 1).toString [Print.tyText u])
    return sequenceOf prog env t u n typed
  if f == heldDequeCall then
    let es := typed []
    let .list u ← (← es.head?).2 | none
    let s := appliedName "Deque" [Print.tyText u]
    if lacksBound prog u "Deinitable" then return (.call (noMatchName (methodCallee s "__init__")) (es.map (borrowedTransfer ·.1)), none)
    return (.call (methodCallee s "$holding") (es.map (·.1)), some (.struct s))
  if f == bitSetCall then
    let es := typed []
    return (bitSetOf? none es).getD (.call (noMatchName "BitSet") (es.map (borrowedTransfer ·.1)), none)
  let (s, m, _) ← calleeMethod f
  if m == "$sized" then
    let ts := (sizeKeywords ((genericOf? s).getD "")).map fun (_, e) => if e matches .bool _ then Ty.bool else .int
    guard (ts.length == n)
    let es := typed ts
    let undying := genericOf? s == some "Deque" && ((appliedArguments prog s).getD []).any (lacksBound prog · "Deinitable")
    guard (undying || (es.zip ts).any fun ((_, u), t) => u.any (· != t))
    return (.call (noMatchName (methodCallee s "__init__")) (es.map (borrowedTransfer ·.1)), some (.struct s))
  guard (m == "$from")
  guard (genericOf? s == some "BitSet")
  let [(.place p, some (.struct given))] := typed [] | none
  guard (genericOf? given == some "BitSet")
  pure (.call f [.place (.field p entriesField)], some (.struct s))

end MojoGrimoire.Parse
