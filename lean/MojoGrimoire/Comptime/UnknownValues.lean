import MojoGrimoire.Comptime.Names
import MojoGrimoire.Parse.Callees

/-!
The value of an expression in code whose parameters have no values yet: only its normal form
is known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `e`, which inference makes of an integer literal, still holds an integer. -/
def holdsWhole : Expr → Bool
  | .int _ | .num (.int _) => true
  | .call _ [e] | .list _ [e] => holdsWhole e
  | _ => false

/-- The callee that marks a float made of an integer literal. -/
def wholeFloat : Name := "$wholeFloat"

/-- The argument that a program writes as `e`, and of which inference makes `e'`, as a normal form tells it: an
integer literal that becomes a float is another value than a float literal, `V(2)` than `V(2.0)`. -/
def literalPart (st : State) (e e' : Expr) : Expr :=
  match norm st.table false e with
  | .int none _ => if holdsWhole e' then e' else .call wholeFloat [e']
  | .float x => .num (.literal x)
  | _ => e'

/-- The default value of the parameter `x` of the initializer with the number `i` of the struct `s` as the
program writes it. -/
def writtenDefault? (st : State) (s : Name) (i : Nat) (x : Name) : Option Expr := do
  let written := ((st.structs.lookup s).map (·.1)).getD s
  (← st.source.defaults.lookup (overloadName (written ++ ".__init__") i)).lookup x

mutual
/-- The expression `e` in brackets as its normal form is made of it, where inference makes `e'` of it. A
call of an initializer stands there as the initializer that it chooses with all of its arguments, each in its
place and converted, so `V(1)` and `V(1, b=0)` are one value where `b` is 0 when it is left out (#2507). -/
def chosenCall (st : State) : Expr → Expr → Expr
  -- The elements of `[1, 2.0]` tell which of them were integers.
  | .list _ es, e' => .call wholeFloat (e' :: es.map fun e => .bool (norm st.table false e matches .int none _))
  | .call f args, e' =>
    let given := chosenCalls st args
    -- `Float64(2)` is what `2` becomes where a `Float64` is expected.
    if let (true, [part]) := ((keywordName? f).isSome || (NumTy.ofName? f).isSome || f == bracedCall, given) then part e' else
    let bound : Option Expr := do
      let .call g es := e' | none
      let sd ← findStruct st.out (baseName g)
      let (c, k) ← (initCallees st.out sd).zipIdx.find? (·.1.cand.name == g)
      let filled ← (bindArgs (c.params.map (·.2)) (args.map (splitKeyword · |>.1))).toOption
      guard (filled.length == es.length)
      let parts ← ((c.params.zip filled).zip es).mapM fun (((_, p), i), e') => match i with
        | some i => given[i]?.map (· e')
        | none => (writtenDefault? st sd.name k p.name <|> p.default).map (literalPart st · e')
      pure (.call g parts)
    bound.getD (literalPart st (.call f args) e')
  | e, e' => literalPart st e e'

/-- What `chosenCall` makes of what inference makes of each of the arguments `es`. -/
def chosenCalls (st : State) : List Expr → List (Expr → Expr)
  | [] => []
  | e :: es => chosenCall st e :: chosenCalls st es
end

/-- The value of the expression `e` in the pass that checks every declaration,
which computes nothing: what its normal form tells of it. A statement of the
program checks the expression where it stands. -/
def unknownValue (sc : Scope) (t : Ty) (e : Expr) : M Meaning := do
  let st ← get
  let checks (t : Ty) : Stmt := if t == .unknown then .discard e else .decl s!"check__v{st.fresh}" t (some e)
  if let .call f [] := e then
    if let some _ := st.table f then
      if let some fd := findFun st.out f then
        if t == .unknown || t == fd.result then return .value e fd.result
  addExtra (checks t)
  modify fun st => { st with fresh := st.fresh + 1 }
  -- A value made of one that has an error has that error (#1595).
  if let some m := markIn? [e] then
    let why := match m with
      | .call m _ => (st.marks.lookup m).getD .failedEvaluation
      | _ => .failedEvaluation
    return .value (.call (← marked why) []) t
  match ← typeWhere st.out (declScope sc.within.name) id t e with
  | none => pure (.value (.call (← marked .failedEvaluation) []) t)
  | some (u, e') =>
    -- A function that is no value of the type leaves a call to another declaration of its name.
    if let (true, .funRef f, .fn ..) := (st.choosing, e', t) then
      let named := if isAmbiguousName f then markedBaseName f else baseName f
      if (valuesOf st.out named t).isEmpty then reject sc (.typeMismatch t .unknown)
    let u := settledTy u
    if takesReference u then return .value e u
    let made := !(e matches .call "$if" _) && runsMethod (findStruct st.out · |>.isSome) e
    let n := match norm st.table false (if made then chosenCall st e e' else e), u with
      | .other k, .num (.int j) => .atom j k
      | n@(.int ..), .num _ | n@(.bool _), .bool | n@(.bool _), .num .bool => n
      | n, _ => .other n.key
    pure (.value (← symbolFor n u) u)

end MojoGrimoire.Comptime
