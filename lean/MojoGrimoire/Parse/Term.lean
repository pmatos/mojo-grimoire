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
