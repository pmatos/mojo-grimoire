import MojoGrimoire.Core.MadeCopies
import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.Machine
import MojoGrimoire.Check.MethodSignature

/-!
What `T(copy=x)` makes (#1891, `MojoGrimoire.Core.copyMaker`).

It is a call of a function that takes `x` and moves it out. Where `x` is copied, as
it is unless the call is its last use, the copy is the value of the call
(`givesCopy`). An argument of a parameter that reads or owns it takes `x` itself
(`argumentOf`), and so does a method that only reads or owns its receiver
(`receiverOf`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the operation at the top of `e` is a call that returns a
reference, where `tyOf` gives the type of a place. -/
def refersAtTop (prog : Program) (tyOf : Place → Option Ty) : Expr → Bool
  | .withDrops e .. => refersAtTop prog tyOf e
  | .call f _ => (callSig prog f).toOption.any (·.origin.isSome)
  | .method p m es => ((tyOf p).bind (methodSig prog · m es.length |>.toOption)).any (·.origin.isSome)
  | _ => false

/-- Whether the pending argument `p` copies a value that a place holds. -/
def copiesHeld : Pending → Bool
  | .copy (.loc _) | .copy (.last ..) => true
  | .copy (.getter fd ..) => fd.origin.isSome
  | _ => false

/-- Whether the function `fd` gives the argument among `args` as its result, with
no move: the copy that `T(copy=x)` makes of a value that a place holds, or any
value where nothing sees the function (`MojoGrimoire.Core.isGiver`). -/
def givesCopy (fd : FunDecl) (args : List Arg) : Bool := match args with
  | [.place _] => isCopyMaker fd.name
  | [.value _] => isGiver fd.name
  | _ => false

/-- The expression `e` where an argument takes its value: that of `x` when `e` is
`T(copy=x)` (`Expr.uncopied`), unless `x` is a call that returns a reference, whose
value is copied. -/
def argumentOf (prog : Program) (env : Env) (e : Expr) : Expr :=
  if e.copied?.any fun x => !refersAtTop prog (placeTy prog env) x then e.uncopied else e

/-- The receiver `p` of a call of the method `m` with the arguments `args`: a value
that `T(copy=x)` makes is that of `x`, unless `self` is a reference or the call
returns one into it. -/
def receiverOf (prog : Program) (env : Env) (p : Place) (m : Name) (args : List Expr) : Place :=
  match p with
  | .transferred p => .transferred (receiverOf prog env p m args)
  | .deref k (.temp x e) =>
    let sig := if e.copied?.isSome then ((placeTy prog env p).bind (methodSig prog · m args.length |>.toOption)) else none
    if sig.any fun sig => sig.origin.isNone && sig.self.any fun self => self.conv != .ref && self.conv != .mutable then
      .deref k (.temp x (argumentOf prog env e))
    else p
  | p => p

/-- What an optional value is made of, `e`: a hidden list of its value, which takes
that of `x` when it is `T(copy=x)`, as `argument` says (`argumentOf`). -/
def heldArgument (argument : Expr → Expr) : Expr → Expr
  | .list t es => .list t (es.map argument)
  | .withDrops (.list t es) pre early post => .withDrops (.list t (es.map argument)) pre early post
  | e => argument e

end MojoGrimoire.Interp
