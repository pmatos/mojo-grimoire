import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Parse.InferExpr

/-!
What a write evaluates once, before its value. An augmented assignment
`p += e` is read as `p = p + e`, which names `p` twice, while the compiler
evaluates the indices of `p` once (#1134, #1538). So an index that runs a
call is saved in a variable first (`bindTarget`), and the read and the
write both use the variable. A call that returns the reference in which the
target lies is saved in the same way (#83).

When no index runs a call, each stays where it is, since evaluating it
again has no effect of its own. So does a constant, and a place that is the
index of an element of an `Int`, which the compiler reads after the value.
So does every index of a target with an error, unless a call in the
target returns a reference, so that the check of the assignment reports the
same error as without a call.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Whether evaluating the inferred place `p` runs a call. -/
def placeRunsCall : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => placeRunsCall p
  | .index p i => placeRunsCall p || exprRunsCall i
  | .deref .. => true

/-- Whether evaluating the inferred expression `e` runs a call, as a
subscript of a struct and an operator of one do too. -/
def exprRunsCall : Expr → Bool
  | .int _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => placeRunsCall p
  | .unary _ a | .temp _ a | .withDrops a .. => exprRunsCall a
  | .binary _ a b => exprRunsCall a || exprRunsCall b
  | .list _ es | .listInit _ es => anyRunsCall es
  | .call .. | .callValue .. | .method .. => true

/-- Whether evaluating one of the inferred expressions `es` runs a call. -/
def anyRunsCall : List Expr → Bool
  | [] => false
  | e :: es => exprRunsCall e || anyRunsCall es
end

/-- The outer call that supplies the target location. Calls in indices
are separate operands of the subscript and stay there. -/
def targetCall : Place → Option (Name × Expr)
  | .deref x e => some (x, e)
  | .var _ => none
  | .field p _ | .index p _ | .transferred p => targetCall p

/-- Whether each index in the place `p` is an `Int`. -/
def intIndices (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ | .deref .. => true
  | .field p _ | .transferred p => intIndices prog env p
  | .index p i => intIndices prog env p && (inferExpr prog env .int i).2 == some .int

/-- Whether the augmented assignment to `p` saves its indices although no
call supplies a place in `p`: one of them runs a call, and the target has a
type and no index of a wrong type. A struct's operator method takes the
place `p` once, so its indices stay. -/
def savesIndices (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  let q := inferPlace prog env p
  let valued := match q.ty with
    | none | some (.struct _) => false
    | some _ => true
  valued && placeRunsCall q.place && intIndices prog env p

/-- Whether the place `p` lies in an element of a list or an array, which a
reference can name. The element of an `Int` has no memory origin. -/
def inElement (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ | .deref .. => false
  | .field p _ | .transferred p => inElement prog env p
  | .index p _ => env.placeTy prog p != some .int

/-- Whether the write to `p[i]` reads the index `i` after the value: `p` is
an `Int`, whose setter takes the index as an argument, and `i` is an `Int`
place or a call that returns a reference to one, such as the getter of a
struct. -/
def indexLate (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  env.placeTy prog p == some .int && match inferExpr prog env .int i with
    | (.place _, some .int) => true
    | (e, some .int) => env.refResult prog e
    | _ => false

/-- Whether `p[i]` is a place that the getter of the struct `p` returns by
reference. A struct that has a setter too is left to the read and the write
(#1577). -/
def getsReference (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  match env.placeTy prog p with
  | some t => (declaredMethod prog t "__setitem__").isNone &&
      env.refResult prog (.method p "__getitem__" [i])
  | none => false

mutual
/-- The place `p` with each subscript whose getter returns a reference, in
`p` or in an index that a write reads late, as a call of that getter, whose
result has a name that starts with `key`. -/
def getterCalls (prog : Program) (env : TyEnv) (key : Name) : Place → Place
  | .field p f => .field (getterCalls prog env key p) f
  | .index p i =>
    let q := getterCalls prog env (key ++ "$") p
    if getsReference prog env q i then .deref ("$got" ++ key) (.method q "__getitem__" [i])
    else if indexLate prog env q i then .index q (getterCallsIn prog env (key ++ "$i") i)
    else .index q i
  | .transferred p => .transferred (getterCalls prog env key p)
  | p => p

/-- The late index `i` with the getters in it as calls. -/
def getterCallsIn (prog : Program) (env : TyEnv) (key : Name) : Expr → Expr
  | .place p => .place (getterCalls prog env key p)
  | .list .unknown [e] => .list .unknown [getterCallsIn prog env key e]
  | e => e
end

/-- Whether the place `p` has an index that is not a constant. -/
def variableIndex : Place → Bool
  | .var _ | .deref .. => false
  | .field p _ | .transferred p => variableIndex p
  | .index p i => (constInt i).isNone || variableIndex p

/-- Whether the index `i` of the place `p` is not saved: a constant, or a
place that the write reads late, that runs no call and whose own indices are
constants. Of any other late place, what is evaluated before the value is
saved (`saveLate`). -/
def indexStays (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  (constInt i).isSome || (indexLate prog env p i && match (inferExpr prog env .int i).1 with
    | .place q => !placeRunsCall q && !variableIndex q
    | e => !exprRunsCall e)

/-- Save the call's location before a write. An augmented assignment
also saves computed indices for the read and write. Their names end in the
number of names in scope, which each saved index increases, so that no two
in a block are the same. -/
def bindTarget (prog : Program) (env : TyEnv) : Stmt → Option (List Stmt × Stmt)
  | .assign p rhs => do
    let (x, e) ← targetCall p
    pure ([.refDecl x e], .assign (rebase (.var x) p) rhs)
  | .expr (.call f [.place p, rhs]) => do
    guard (augOps.any (·.1 == f))
    let key ← match (p.refCalls []).head? with
      | some (x, _) => some x
      | none => if savesIndices prog env p then some (toString env.vars.length) else none
    let generic := fun q => genericIndexArg (env.placeTy prog q) "__getitem__"
    let (bindings, q, _) := saveDestination key generic (inElement prog env)
      (indexStays prog env) (indexLate prog env) (getterCalls prog env key p)
    pure (bindings, .expr (.call f [.place q, rhs]))
  | _ => none

end MojoGrimoire.Parse
