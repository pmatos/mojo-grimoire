import MojoGrimoire.Comptime.TypeOf
import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.Parameters

/-!
The constants that a block declares (#1814).

One without parameters is computed where something uses it. One with
parameters in brackets, `comptime M[a: Int] = a * n`, is as one of the file, but
its value also has the names around it, as they stand there
(`tests/sweep/comptime/README.md`, point 2).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `x` names a function that the current block declares, so that a variable
of the block can't take the name. -/
def Scope.nestedHere (sc : Scope) (x : Name) : Bool :=
  ((sc.names.take (sc.names.length - sc.around)).lookup x) matches some (.nested _)

/-- Whether `e` is no value but a type, or something else that only code of
compile time names. An error of `e` is found where it is read. -/
def isNoValue (r : Reader) (sc : Scope) (e : Expr) : M Bool :=
  let read : M Bool := match e with
    | .place p => do
      match ← r.known sc p with
      | some (.family g ..) => pure (constantAt? (← get).source g).isSome
      | some (.type _) | some (.traits _) | some (.handle _) | some (.question ..) | some (.fieldTypes _) => pure true
      | some _ => pure false
      | none => pure ((← typeOrTraits? r sc e).isSome)
    | .method _ "field_types" [] => do pure (← fieldTypes? r sc e).isSome
    | .call "$type" _ => do pure (← typeOrTraits? r sc e).isSome
    | _ => pure false
  caught read fun _ => pure false

/-- Adds the constant `x` with the head `h` and the value `e` to the program as
written, under the owner `owner`, which no program can name, and gives what it is
in the scope `sc`. -/
def addFamily (sc : Scope) (owner x : Name) (h : NestedHead) (e : Expr) : M Meaning := do
  let c : CtConst := { owner := some owner, name := x, sig := { params := h.brackets, claims := h.claims }
                       ty := h.result, value := some e, before := 0 }
  modify fun st => { st with source := { st.source with
    constants := c :: st.source.constants, decorators := st.source.decorators ++ st.nestedSight [constantKey c] } }
  pure (.family (constantKey c) (sc.names.filter fun (y, _) => !h.brackets.any (·.name == y)) [])

/-- What the statement that declares the constant `x` of the type `t` with the value
`e` gives in the scope `sc`: what each of its names is. -/
def localConstant (sc : Scope) (x : Name) (t : Ty) (e : Option Expr) : M (List (Name × Meaning)) := do
  let n := (← get).fresh
  let c : CtConst := { owner := none, name := x, sig := {}, ty := t, value := e, before := 0 }
  modify fun st => { st with fresh := n + 1, opens := st.opens || namesOpenFunctions { structs := [], funs := [], constants := [c] } }
  if let some (h, e) := e.bind localFamily? then return [(x, ← addFamily sc s!"${n}" x h e)]
  let typed (e : Expr) : Expr := match t with
    | .struct k => withOpenTypes k e
    | t => withTypes t e
  let value := e.map typed
  pure (constMeanings s!"${n}." sc.names sc.within sc.wrap x (expectedOf t value) (value.getD (.bool false)))

/-- The error in the expression `e`, where it is a function that a trait asks for
of a type that is not known (`promised`): it is one without a use of the value too. -/
def askedFunction? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  let .place p@(.field (.var x) _) := e | return none
  -- Another member is not read here, since its own errors may come later.
  let some (.type (.struct a)) := sc.names.lookup x | return none
  unless (← get).out.structs.any fun sd => sd.name == a && (sd.archetype || sd.trait) do return none
  match ← r.known sc p with
  | some (.value v (.fn ..)) => pure (markIn? [v])
  | _ => pure none

/-- Rejects the value `e` of the constants `x` when they are several and it is no
tuple of as many values. -/
def checkUnpacked (r : Reader) (sc : Scope) (x : Name) (e : Expr) : M Unit := do
  let count := (x.splitOn ", ").length
  if count < 2 then return
  match e with
  | .call "$tuple" es =>
    if es.length != count then reject sc (.typeMismatch .unknown .unknown)
    for e in es do
      if ← isNoValue r sc e then reject sc (.noMatchingInit (.struct "Tuple"))
  | e => if (literalType? e).isSome || e matches .list .. then reject sc (.typeMismatch .unknown .unknown)

/-- The statements that check the declaration of a constant with the head `h` and
the value `e` in the scope `sc`, for all values of its parameters. -/
def familyChecks (r : Reader) (sc : Scope) (h : NestedHead) (e : Expr) : M (List Stmt) := do
  let before ← takeExtra
  let sig : CtSig := { params := h.brackets, claims := h.claims }
  let params ← unknownParams r h.name sig sc.names
  let facts ← declaredClaims r h.name sig params sc.names sc.facts
  let _ ← caught (do
    let sc := { sc with names := params ++ sc.names, static := true, facts }
    let t ← if h.result == .unknown then pure .unknown else r.ty sc h.result
    let _ ← declaredMeaning r sc h.result t e) addError
  let checks ← takeExtra
  before.forM addExtra
  pure (if checks.isEmpty then [] else [.ifElse (.bool true) checks []])

end MojoGrimoire.Comptime
