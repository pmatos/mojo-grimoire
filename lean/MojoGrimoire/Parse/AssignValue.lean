import MojoGrimoire.Parse.InferExpr

/-!
The values that assignments store, as inference leaves them: the value of
`q[i] = e` through a setter, which is read as it is evaluated
(`eagerValue`, #191), a literal that initializes a value where it stands,
whose elements are read in their turn (`standing`, #1421), the value of an
element of an `Int` (`keptLiteral`, #1538), and a setter called by name
(`writtenSetter`). `MojoGrimoire.Parse.Infer` infers the statements that
store them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The value `e` of `q[i] = e`, which the compiler reads before it calls
the getters of the subscripts read late in `i` (#191): such a subscript is
a call of its getter as a method, made as `e` is evaluated. -/
def eagerValue (prog : Program) : Expr → Expr
  | .call g (.place r :: args) =>
    if lateGetter prog g then .method r "__getitem__" args else .call g (.place r :: args)
  | e => e

mutual
/-- The literal `e` that initializes a value of a known type where it
stands, in a declaration, an assignment, a `return` or a discard
`_: t = e`; `source` is the literal as written. The compiler reads each element in its turn there, a
subscript read late too (#1421), as `eagerValue` does. An element written
`[x]`, which inference replaced by its `Int` element `x`, is a literal
again, built in its turn (#1397). -/
def eagerElems (prog : Program) (source : Expr) : Expr → Expr
  | .list t es => .list t (eagerList prog (match source with | .list _ ss => ss | _ => []) es)
  | e => e

/-- Each element of `es` as `eagerElems` says, written as in `sources`. -/
def eagerList (prog : Program) (sources : List Expr) : List Expr → List Expr
  | [] => []
  | .list t xs :: es =>
    eagerElems prog (sources.headD (.list t xs)) (.list t xs) :: eagerList prog sources.tail es
  | e :: es =>
    let v := eagerValue prog e
    (if sources.head? matches some (.list .unknown [_]) then .list .int [v] else v) ::
      eagerList prog sources.tail es
end

/-- The value `e`, written `source`, that initializes a value of the type
`t` where it stands: its literals are read as `eagerElems` says when `t`
takes a literal. -/
def standing (prog : Program) (t : Ty) (source e : Expr) : Expr :=
  match t with
  | .list _ | .array .. | .int => eagerElems prog source e
  | _ => e

/-- The value `e`, written `source`, that an element of an `Int` takes. A
literal `[x]` of type `Int` stays one: it is an operation, which is done
with what it reads before the setter reads the index (#1538). -/
def keptLiteral (source e : Expr) : Expr :=
  match source, e with
  | .list .unknown [_], .list .. => e
  | .list .unknown [_], e => .list .int [e]
  | _, e => e

/-- The call `S.__setitem__(q, i, v)` that a program writes, as the method
call `q.__setitem__(i, v)`: only `q[i] = v` types `v` against what the
getter gives, and that assignment is the call of the setter by name. -/
def writtenSetter (prog : Program) (env : TyEnv) : Expr → Expr
  | .call f (.place q :: args) =>
    match calleeMethod f with
    | some (s, "__setitem__", false) =>
      if (inferPlace prog env q).ty == some (.struct s) then .method q "__setitem__" args
      else .call f (.place q :: args)
    | _ => .call f (.place q :: args)
  | e => e

end MojoGrimoire.Parse
