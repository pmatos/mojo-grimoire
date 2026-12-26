import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.String
import MojoGrimoire.Parse.InferFn
import MojoGrimoire.Parse.DefaultValues
import MojoGrimoire.Check.NoCopy

/-!
Two forms of a method call whose receiver decides alone what is called: the
copy `p.copy()` of a place, and `S.m(…)`, a method called by the name of its
struct (`MojoGrimoire.Parse.InferExpr`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The copy `p.copy()` of the place `p`, whose type is `t`, and its type: a
call of a field named `copy`, or of a method that the struct declares, before
the copy that every such value has. A function and `None` have no `copy` of their
own, but stand for a type parameter that has: in an instance their copy is the
value itself (#1597), and so is that of what a loop holds for its name. -/
def TyEnv.copyOf (env : TyEnv) (prog : Program) (p : Place) (t : Option Ty) : Expr × Option Ty :=
  if let some e := env.stringGetter prog p then stringCall "copy" e [] else
  -- A view whose type names its origin keeps that in a copy.
  if t matches some (.listIter _ (.held ..)) then (.place p, t) else
  if textTy t then receiverCall t "copy" (stringReceiver p) [] else
  match t.bind fun t => (fieldOf prog t "copy").toOption with
  | some ft =>
    (callableCall? prog (fun _ => []) (.place (.field p "copy")) (some ft)).getD
      (.method p "copy" [], none)
  | none =>
    match t.bind fun t => declaredMethod prog (some t) "copy" with
    | some (s, fd) => (match p with
      | .deref _ e@(.call ..) => .call (methodCallee s "copy") [e]
      | _ => .method p "copy" [], some fd.result)
    | none => (if (env.inInstance || (splitPlace p).1.startsWith "$") && t.any noAttributes then .place p else .copy p, t)

/-- The call `S.m(…)` of the method `m` of the struct `sd`, named `s`, as a
function whose first argument is the receiver, and its type. `typed` are the
arguments inferred with no type expected. `infer` infers them for the
parameters that they are passed to, and `reuse` does so for an overload, which
`typed` has chosen. The origins in the name `s`, `V[origin_of(a)]`, are found first. -/
def TyEnv.namedMethodCall (env : TyEnv) (prog : Program) (sd : StructDecl) (s m : Name)
    (typed : Thunk (List (Expr × Option Ty))) (count : Nat) (reuse infer : List Param → List Expr) :
    Expr × Option Ty :=
  let s := if (heldParts s).2.isEmpty then s else match resolveOrigins prog env.located (.struct s) with
    | .struct s => s
    | _ => s
  match env.overloadCall prog (methodCandidates prog (.struct s) m) m typed false reuse
      (.call <| Check.namedCallee s ·) with
  | some r => r
  | none =>
  match findMethod sd m with
  | some fd =>
    let sig := funSig fd false
    (.call (Check.namedCallee s m) (infer sig.params ++ defaultArgs prog (methodCallee s m) count),
      some sig.result)
  | none => (.call (Check.namedCallee s m) (infer []), none)

end MojoGrimoire.Parse
