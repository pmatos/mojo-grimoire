import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Parse.InferExpr

/-!
How a literal reads its elements where it gives a variable, a result or an
element of a collection its value (`standing`, `keptLiteral`): each element is
read in its turn, a subscript read late too (#1397, #1421), while elsewhere
such a subscript is read when the literal is built.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The literal `e` that initializes a value of a known type where it
stands, in a declaration, an assignment, a `return` or a discard
`_: t = e`; `source` is the literal as written. The compiler reads each element in its turn there, a
subscript read late too (#1421), as `eagerValue` does. An element written
`[x]`, which inference replaced by its `Int` element `x`, is a literal
again, built in its turn (#1397). -/
def eagerElems (prog : Program) (source : Expr) : Expr → Expr
  | .list t es => .list t (eagerList prog (match source with | .list _ ss => ss | _ => []) es)
  | .call f es => match source with
    | .list _ ss => .call f (if f.startsWith vectorPrefix then eagerList prog ss es else es)
    | _ => .call f es
  | e => e

/-- Each element of `es` as `eagerElems` says, written as in `sources`. -/
def eagerList (prog : Program) (sources : List Expr) : List Expr → List Expr
  | [] => []
  | .list t xs :: es =>
    eagerElems prog (sources.headD (.list t xs)) (.list t xs) :: eagerList prog sources.tail es
  | e :: es =>
    let v := eagerValue prog e
    (if sources.head? matches some (.list .unknown [_]) && !(v matches .num _) then .list .int [v] else v) ::
      eagerList prog sources.tail es
end

/-- The value `e`, written `source`, that initializes a value of the type
`t` where it stands: its literals are read as `eagerElems` says when `t`
takes a literal. -/
def standing (prog : Program) (t : Ty) (source e : Expr) : Expr :=
  match t with
  | .list _ | .array .. | .num _ => eagerElems prog source e
  | t => if (t.lanes?).isSome then eagerElems prog source e else e

/-- The value `e`, written `source`, that an element of an `Int` takes. A
literal `[x]` of type `Int` stays one: it is an operation, which is done
with what it reads before the setter reads the index (#1538). -/
def keptLiteral (source e : Expr) : Expr :=
  match source, e with
  | .list .unknown [_], .list .. | .list .unknown [_], .num _ => e
  | .list .unknown [_], e => .list .int [e]
  | _, e => e

end MojoGrimoire.Parse
