import MojoGrimoire.Comptime.Names

/-!
The value of an expression in code whose parameters have no values yet: only its normal form
is known.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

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
    let n := match norm st.table false e, u with
      | .other k, .num (.int j) => .atom j k
      | n@(.other _), .struct _ | n@(.int ..), .struct _ => if u == indexTy then indexNorm n else .other n.key
      | n@(.int ..), .num _ | n@(.bool _), .bool | n@(.bool _), .num .bool => n
      | n, _ => .other n.key
    pure (.value (← symbolFor n u) u)

/-- The error of the member `k` of the type `m`, which the program names `h`, where a type stands and `k` is none: a
method of the struct is a value. -/
def lackedType (h k : Name) (m : Meaning) : M CheckError := do
  let isMethod ← match m with
    | .type (.struct x) => pure ((← sourceStruct? x).any (·.methods.any (·.name == k)))
    | _ => pure false
  pure (if isMethod then .valueAsType s!"{h}.{k}" else .unknownAttribute h k)

end MojoGrimoire.Comptime
