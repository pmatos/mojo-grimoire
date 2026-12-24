import MojoGrimoire.Print.Type
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.RefCalls

/-!
What a postfix chain reads: a place or an expression, the place that a
further postfix form reads from it, and what brackets and dots after a name
or a member mean. `MojoGrimoire.Parse.chain` reads the chain itself.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a postfix chain has read so far: a place, or an expression. -/
inductive Term where
  | place (p : Place)
  | expr (e : Expr)

/-- The expression a term stands for: a place used as a value. -/
def Term.toExpr : Term → Expr
  | .place p => .place p
  | .expr e => e

/-- The place a postfix form reads from the term `t`: a place itself, or
the location that a call names, at the point of use. The result of an
operator is such a value only before a `member` or an index (#238, #1813). Any other value
is `message`. A call `f[a](…)` is one of a value only when `f` is no
function with parameters in brackets, and is then outside the subset
(`outsideValueCall`). -/
def Term.asPlace (message : String) (member := false) : Term → P Place
  | .place p => pure p
  | .expr e@(.call ..) | .expr e@(.method ..) | .expr e@(.copy ..) | .expr e@(.str _) => callPlace e
  | .expr e@(.unary ..) => if member then callPlace e else fail message
  | .expr e@(.callValue _ (.place (.index (.var _) _)) _) => callPlace e
  | .expr e@(.listInit ..) | .expr e@(.list (.list _) []) | .expr e@(.list (.fn ..) _) => callPlace e
  | .expr e@(.binary ..) => if member then callPlace e else fail message
  | .expr _ => fail message

/-- Whether the applied type just read ends an index in brackets, where the
file imports `Variant`: in `v[List[Int]]` it is the type that a variant is asked
for (#2059). -/
def atVariantType : P Bool := do
  pure ((← get).imports.contains "Variant" && ((← atSym "]") || (← atSym ",")))

/-- The arguments `args` of the construction of a variant, whose value may be
given by its name, `value` (#2059). A name that no initializer has makes one
argument too many. -/
def variantValues (args : List Expr) : P (List Expr) := do
  let (names, values) := (args.map splitKeyword).unzip
  if names.all (·.isNone) || names == [some "value"] then return values
  if names.any fun x => [some "copy", some "move", some "init_with"].contains x then
    fail "a variant made from another variant or by a function"
  pure (values ++ [.int 0])

/-- The arguments `args` of the construction of a static tuple (#2060), whose
one value may be given by its name, `fill`. No initializer has another name. -/
def staticValues (args : List Expr) : P (List Expr) := do
  let (names, values) := (args.map splitKeyword).unzip
  pure (if names.all (·.isNone) || names == [some "fill"] then values else [.call (noMatchName "StaticTuple") values])

/-- The generic types that `collectionValue` makes. -/
def collectionNames : List Name := ["Deque", "LinkedList", "BinaryHeap", "BitSet"]

/-- The generic types of which a file may name a member: `Counter[Int].fromkeys`. -/
def memberTypes : List Name := ["StaticTuple", "IndexList", "Counter"] ++ collectionNames

/-- What the arguments `args` make of the type `t`, an application of the
generic type `g` of deques, linked lists, heaps or sets of small numbers, or
of the type of `g` that they give: a value of these elements, or one by the
keywords of `makerNames` (#2061). The list of `elements` is no literal, whose
type nothing would give. -/
def collectionValue (g : Name) (t : Option Ty) (args : List Expr) : P Expr := do
  let (names, values) := (args.map splitKeyword).unzip
  let other := Expr.call (noMatchName g) values
  let made (m : Name) := (t.map fun t => methodCallee (Print.tyText t) m).getD heldDequeCall
  if names.all (·.isNone) then
    return match t with
      | some t => if args.isEmpty || g == "Deque" || g == "LinkedList" then .list t values else other
      | none => if args.isEmpty then other else
          if g == "Deque" then .call dequeCall values else if g == "LinkedList" then .call linkedListCall values else other
  let given := (names.map (·.getD "")).zip values
  if let ("BitSet", some _, [("resized_from", .place p)]) := (g, t, given) then
    return .call (made "$from") [.place p]
  let sizes := sizeKeywords g
  let elements := given.lookup "elements"
  let known := given.all fun (x, _) => (g == "Deque" && x == "elements") || (sizes.lookup x).isSome
  if !known || elements.any (· matches .list ..) || t.isNone && elements.isNone then return other
  let sizes := sizes.map fun (x, e) => (given.lookup x).getD e
  pure (elements.elim (.call (made "$sized") sizes) fun e => .call (made "$holding") (e :: sizes))

/-- Whether, after the name `List`, a field of it is next that the model
reads: a name that `List` lacks, or a member of `List` that an assignment,
augmented or not, follows. -/
def atListField : P Bool := do
  match ← peek, ← peek2 with
  | some (.sym "."), some (.ident a) =>
    if !Check.listAttributes.contains a then pure true
    else
      let assigned := match ← peek3 with
        | some (.sym s) => s == "=" || (augOps.lookup s).isSome
        | _ => false
      pure (Check.listImmutableMembers.contains a && assigned)
  | _, _ => pure false

/-- The declaration that brackets after the place `p` name, as `applied`
reads them (`appliedPlace`). After a member they name a method only when a
call follows: in `m.cells[i, j]` they hold indices (#1740). -/
def appliedCallee (p : Place) (applied : P (Option Place)) : P (Option Place) := do
  let st ← get
  let q ← applied
  if p matches .var _ then return q
  if ← atSym "(" then return q
  set st
  return none

end MojoGrimoire.Parse
