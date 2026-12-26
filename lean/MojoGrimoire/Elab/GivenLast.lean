import MojoGrimoire.Elab.Late

/-!
The values that hold a pointer and that an operation takes at their last use
(#1822, #1825).

A call that owns such a value may read what the pointer leads to, so this
lives until the call is done (`MojoGrimoire.Elab.readsOnce`). The value itself
dies as any other that a call owns: once the operands are read, so that it
moves into the call.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The operands of the operation `e`, each with its parameter, the receiver of a
method first. -/
def ownedOperands (prog : Program) (env : TyEnv) : Expr → List (Param × Expr)
  | .method p m es => ((methodSigOn prog env p m es.length).elim [] (·.allParams)).zip (.place p :: es)
  | .call f es => (callParams prog f).zip es
  | .callValue t _ es => (valueParams t).zip es
  | _ => []

/-- The variables among `post`, which die once the operation `e` is done, that it
takes for a parameter that owns them and holds a pointer. No other operand may use them,
unless it is read into a register. -/
def givenLast (prog : Program) (sl : Slots) (env : TyEnv) (e : Expr) (post : List Place) : List Place :=
  if post.isEmpty then [] else
  let operands := (ownedOperands prog env e).zipIdx
  post.filter fun q => operands.any fun ((prm, a), k) =>
    (prm.conv == .owned || prm.conv == .deinit) && holdsPointer prm.ty &&
    (match a with
      | .place (.var x) | .place (.deref _ (.temp x _)) => q == .var x
      | _ => false) &&
    operands.all fun ((other, b), j) => j == k || other.ty.byValue || !(uses sl b).contains q

/-- Whether each of `es`, from which a literal of the type `t` is built, is read once
it is made: not the value that makes a struct with a pointer, since what this leads
to lives longer than the struct. -/
def elementModes (t : Ty) (es : List Expr) : List Bool :=
  es.map fun _ => !(t matches .struct _ && holdsPointer t)

/-- Whether the operand `e` is a literal whose load-time drops are its
own, a literal `[e]` of one `Int`, which is the value of `e`, excepted. -/
def wrapLiteral : Expr → Bool
  | .list .int [_] => false
  | .list .. => true
  | .temp _ e => wrapLiteral e
  | _ => false

end MojoGrimoire.Elab
