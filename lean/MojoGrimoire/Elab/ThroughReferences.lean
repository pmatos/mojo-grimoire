import MojoGrimoire.Elab.CapturedNames
import MojoGrimoire.Elab.SourceDeaths

/-!
Which operands an operation reads through a reference (#1594,
`tests/sweep/silent-moves/README.md`).

A `ref` variable that a statement declares, what a closure captured by reference, in its body, an element of a list, of an array or of a
tuple, and what a call returns by reference are read through a reference. A variable, a
field of one and a parameter are not, whatever the parameter's convention, and a
view that a call returns is a value.

Beside such an operand, a value that moves at its last use into a parameter that owns
it moves into a temporary first (`MojoGrimoire.Elab.moveArgs`), and a move that would
otherwise not be made is made (`MojoGrimoire.Elab.silentMove`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether elaboration or the parser made the variable `x`, which no program names. -/
def isHiddenName (x : Name) : Bool := isTempName x || x.startsWith "$"

/-- The types of the variables after `ref x = e`, where `env` gives them before, with the
variables that `x` may refer into (`refersFrom`, found as `refersFromCounted` does). -/
def bindsRef (prog : Program) (env : TyEnv) (x : Name) (e : Expr) : TyEnv :=
  let t : Option Ty := match e with
    | .place p => placeTyOf prog env p
    | e => (refCallee prog env e).map (·.1.result)
  (t.map (x, ·)).toList ++ (refMark x, .noneType) :: ((refersFromCounted env x e).value ++ env)

/-- Whether `x` is a `ref` variable that a statement declares (`bindsRef`). -/
def isRefVariable (env : TyEnv) (x : Name) : Bool :=
  !isHiddenName x && env.any (·.1 == refMark x)

/-- Whether the closure that a call of `f` makes captures by reference what is itself read through a reference. -/
def capturesThrough (prog : Program) (env : TyEnv) (f : Name) : Bool :=
  (heldNames prog f).any fun x => isRefVariable env x || x == "self" && isRefVariable env "self__c" || isRefVariable env (capturedName x)

/-- Whether the field `f` of `p` is an element of a tuple that a program names. -/
def isTupleElement (p : Place) (f : Name) : Bool := f.all Char.isDigit && !isHiddenName (rootOf p)

/-- Whether a call with the signature `sig` returns a reference, other than a view. -/
def givesReference (sig : Option Signature) : Bool :=
  sig.any fun sig => sig.origin.isSome && !isView sig.result

mutual
/-- Whether the place `p` is reached through a reference. -/
def placeThrough (prog : Program) (env : TyEnv) : Place → Bool
  | .var x => isRefVariable env x
  | .field p f => isTupleElement p f || placeThrough prog env p
  | .index _ _ => true
  | .deref _ e => readThrough prog env e
  | .transferred _ => false

/-- Whether the operand `e` is read through a reference. -/
def readThrough (prog : Program) (env : TyEnv) : Expr → Bool
  | .place p => placeThrough prog env p
  | .withDrops e _ _ _ | .temp _ e => readThrough prog env e
  | .call f _ => givesReference (callSig prog f).toOption
  | .method p m es => givesReference (methodSigOn prog env p m es.length)
  | _ => false
end

end MojoGrimoire.Elab
