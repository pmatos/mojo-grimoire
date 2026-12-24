import MojoGrimoire.Parse.InferExpr

/-!
A variable whose type is written without its parameters (#1819):
`var xs: List = [1, 2]`.

The initial value gives them, once and for good, so the variable is declared
as one with the whole type written. A literal gives a list the type that its
first element has alone, and the others are converted to it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name that `s` is with nothing in brackets but `_` or `...`, which leave
the parameters open as the name alone does. -/
def openedName (s : Name) : Name :=
  ((s.dropSuffix? "[_]" <|> s.dropSuffix? "[...]").map (·.toString)).getD s

/-- Whether a variable of the type `t` with a value has its parameters in
brackets from that (`bareDecl`), in the program `prog`. -/
def isBareType (prog : Program) : Ty → Bool
  | .struct s => ["List", "Array", "SIMD", "Scalar"].contains (openedName s) && (findStruct prog (openedName s)).isNone
  | _ => false

/-- Whether `u` is a type that `s`, written alone, can stand for. -/
def standsFor (s : Name) (u : Ty) : Bool :=
  match s, u with
  | "List", .list _ | "Array", .array .. | "Scalar", .num _ => true
  | "SIMD", u => u.vector?.isSome
  | _, _ => false

/-- The type and the initial value of a variable declared with the type `t`
and the initial value `init`, where `t` has its parameters from `init` when it
is written without them. `infer` gives an expression its type on its own. A
value of another type fits no such type, and an empty literal says nothing of
the parameters. -/
def bareDecl (prog : Program) (infer : Expr → Expr × Option Ty) (t : Ty) (init : Option Expr) :
    Ty × Option Expr :=
  match t, init with
  | .struct s, some e =>
    if !isBareType prog t then (t, init) else
    let s := openedName s
    let own (e : Expr) := let r := infer e; materialized r.1 r.2
    match s, e with
    | "List", .list .unknown [] | "Array", .list .unknown [] => (.unknown, some (.call (noMatchName s) []))
    | "List", .list .unknown (first :: _) => ((own first).elim .unknown .list, init)
    | _, _ => match own e with
      | none => (.unknown, init)
      | some u => (if standsFor s u then u else .list .noneType, init)
  | _, _ => (t, init)

/-- The type written in `ref x: T = e`, if there is one, and `e`
(`typedRefCall`). -/
def typedRef : Expr → Option Ty × Expr
  | .call "$typed" [.list t _, e] => (some t, e)
  | e => (none, e)

/-- Whether the type `t`, written without its parameters, can stand for `u`. -/
def standsAlone (prog : Program) (t u : Ty) : Bool :=
  match t with
  | .struct s => (findStruct prog s).isNone && standsFor (openedName s) u
  | _ => false

/-- The type written for the reference to the value `e`, with that value, when
its own type is another one. No conversion happens, for it would make a new
value. A literal has no storage to refer to, whatever the type. -/
def misfitRef (prog : Program) (infer : Expr → Expr × Option Ty) (written : Option Ty) (e : Expr) :
    Option (Ty × Expr) := do
  let t ← written
  let (e, u) := infer e
  guard !constantArg e
  let u ← materialized e u
  guard (t != u && !standsAlone prog t u)
  pure (t, borrowedTransfer e)

end MojoGrimoire.Parse
