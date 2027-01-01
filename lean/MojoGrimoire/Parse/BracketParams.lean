import MojoGrimoire.Parse.Words
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Comptime

/-!
Parameters in brackets, `[n: Int, T: K & L = Int, *ns: Int]`: of a declaration, of a
`lambda` and of a function type.

`value` reads an expression, `type` a type and `bare` a type that nothing goes on after,
each with some fuel. After the `:` of a parameter, names joined by `&` are kept as they
are: whether `K` in `[n: K]` is a trait or the type of a value depends on its declaration.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the name of a trait, or a function type that is one. -/
def boundNameOf (bare : P Ty) : P Name := do
  unless ← atKw "def" do return ← name
  match ← bare with
  | .struct k => if isThinText k then fail "expected a trait" else pure k
  | _ => fail "expected a trait"

/-- Whether the name `x` stands for something that is no trait in the file being read: a
type or a function, or a constant whose value is a literal. -/
def namesNoTrait (x : Name) : P Bool := do
  if (← get).noTraits.any (·.1 == x) then return true
  return !(Check.nameKind { structs := [], funs := [] } x matches .trait | .unknown)

/-- Reads what follows the `:` of a parameter in brackets: names joined by
`&`, or a type that is no name. Names joined that are not all traits are an
expression in the place of a type (`expressionAsType`). -/
def paramBoundOf (bare type : P Ty) (fuel : Nat) : P (List Name × Ty) := do
  match (names bare fuel).run (← get) with
  | .ok (ks, st) =>
    let ends := [.sym ",", .sym "]", .sym "=", .ident "where"]
    let joinsOthers ← if ks.length < 2 then pure false else ks.anyM namesNoTrait
    if st.toks.head?.any (ends.contains ·.tok) && !joinsOthers then
      set st
      return (ks, .unknown)
  | .error _ => pure ()
  return ([], ← type)
where
  /-- Reads names joined by `&`. -/
  names (bare : P Ty) : Nat → P (List Name)
    | 0 => fail "a bound too long"
    | n + 1 => do
      let k ← boundNameOf bare
      if ← acceptSym "&" then pure (k :: (← names bare n)) else pure [k]

/-- The error of a second `*` among parameters in brackets. -/
def twoStars : String := "cannot have two '*' markers in the same parameter list"

/-- Reads parameters in brackets after their `[`, up to their `]`. After `*`
they take their arguments by name only, and the ones before `//` only from
the arguments of the call. A function type (`inType`) may leave out their names. -/
def readParams (value : P Expr) (bare type : P Ty) (n : Nat) (kind : CtKind) (before : Nat := 0)
    (slash := false) (inType := false) : P (List CtParam) :=
  match n with
  | 0 => fail "a parameter list too long"
  | n + 1 => do
    if ← acceptSym "]" then return []
    if ← acceptSym "//" then
      if before == 0 then fail "`//` must follow at least one parameter"
      if slash then fail "only one `//` in a parameter list"
      unless (← acceptSym ",") || (← atSym "]") do fail "expected `]`"
      return ← readParams value bare type n kind before true inType
    if ← acceptSym "/" then
      if before == 0 then fail "'/' marker cannot be used at the start of the parameter list"
      unless (← acceptSym ",") || (← atSym "]") do fail "expected `]`"
      return ← readParams value bare type n kind before slash inType
    if (← atSym "*") && (← peek2) == some (.sym ",") then
      let _ ← next
      let _ ← next
      if kind == .keyword then fail twoStars
      return ← readParams value bare type n .keyword before slash inType
    let variadic ← acceptSym "*"
    if variadic && kind == .keyword then fail twoStars
    -- In a function type a name may be left out: what stands there is the type then.
    let named := !inType || (← peek2) == some (.sym ":")
    let x ← if named then nonDiscardName else pure ""
    let (bounds, ty) ← if !named || (← acceptSym ":") then paramBoundOf bare type n else pure ([], .unknown)
    let default ← if ← acceptSym "=" then
        match ← wholeArg value with
        | .ok e => pure (some e)
        | .error e => match ← wholeArg type with
          | .ok t => pure (some (typeValue t))
          | .error _ => throw e
      else pure none
    if variadic && default.isSome then fail "variadic arguments must not have defaults"
    let p : CtParam := { kind := if variadic then .variadic else kind, name := x, bounds, ty, default }
    let more ← acceptSym ","
    unless more || (← atSym "]") do fail "expected `]`"
    let ends ← peek
    let kind' : Option CtKind := if !more then none else if ends == some (.sym "//") then some .inferred
      else if ends == some (.sym "/") then some .positional else none
    let rest ← readParams value bare type n (if variadic then .keyword else kind) (before + 1) slash inType
    return { p with kind := kind'.getD p.kind } :: rest

/-- The parameters `ps` with those before the last one that is `inferred`
inferred too: they stand before one `//`. Those after them and before the last
one that is `positional`, before a `/`, are positional too. -/
def markInferred (ps : List CtParam) : List CtParam :=
  let last (k : CtKind) := ((ps.zipIdx.filter fun (p, _) => p.kind == k).getLast?.map (·.2 + 1)).getD 0
  ps.zipIdx.map fun (p, i) => if i < last .inferred then { p with kind := .inferred }
    else if i < last .positional then { p with kind := .positional } else p

end MojoGrimoire.Parse
