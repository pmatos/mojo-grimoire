import MojoGrimoire.Core.Library

/-!
The types of errors (#1918).

A function declared `raises X` raises values of the type `X`, and one
declared `raises` alone those of Mojo's `Error`. The names here are those of
the calls that stand for the handlers of a `try` which name a type, and for
what they do with the current error. No program can write them.
-/

namespace MojoGrimoire.Core

/-- What a function is declared as beside its arguments and result (`Effect`):
`raises`, and with which type of error, where `plain` is `raises` alone, or with
the conventions of C or those that a text names. -/
inductive Raising where
  | none
  | plain
  | error (type : Ty)
  | abiC
  | abi (text : String)
  deriving BEq, Repr

/-- The type of the errors that `raises` alone names, Mojo's `Error`. -/
def errorType : Ty := .struct "Error"

/-- The type of an `Error` of the library as a run records it, by a name that no
program can declare. -/
def builtinErrorType : Ty := .struct "Error$builtin"

/-- The type that `raises Never` names. A function declared so raises
nothing. -/
def neverType : Ty := .struct neverName

/-- Whether a function declared so may raise. -/
def Raising.any : Raising → Bool
  | .plain => true
  | .error t => t != neverType
  | _ => false

/-- Whether `raises` is written. An error in a function that `raises Never` is one of
the wrong type there. -/
def Raising.written : Raising → Bool
  | .plain | .error _ => true
  | _ => false

/-- The type of the errors, `Error` unless another is written. -/
def Raising.type : Raising → Ty
  | .error t => t
  | _ => errorType

/-- What the type of a function declared so says of its calls. -/
def Raising.effect (r : Raising) : Effect :=
  match r with
  | .abiC => .abiC
  | .abi text => .abi text
  | r => r.any

/-- The declaration that has the effect `e`, with `Error` for its errors. -/
def Raising.ofEffect : Effect → Raising
  | .plain => .none
  | .mayRaise => .plain
  | .abiC => .abiC
  | .abi text => .abi text

/-- The type of the errors that a function type with the parameters `ps` names, if
it names one (`raisesName`). -/
def FnParams.raised : FnParams → Option Ty
  | .nil => none
  | .cons x _ t ps => if x == some raisesName then some t else ps.raised

/-- The parameters `ps` with `e` as the type of the errors (`raisesName`). -/
def FnParams.raising (e : Ty) : FnParams → FnParams
  | .nil => .cons (some raisesName) .read e .nil
  | .cons x c t ps => .cons x c t (ps.raising e)

/-- The parameters `ps` without the type of the errors (`raisesName`). -/
def FnParams.unraised : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => if x == some raisesName then ps.unraised else .cons x c t ps.unraised

/-- The function type with the parameters `ps` and the result `r` of a function
declared so. It names the type of its errors, but for the library's `Error`. -/
def Raising.fnTy (raises : Raising) (ps : FnParams) (r : Ty) : Ty :=
  match raises with
  | .error t => .fn (if t == errorType then ps else ps.raising t) r .mayRaise
  | raises => .fn ps r raises.effect

/-- How a function of the function type `t` is declared. -/
def Raising.ofFnTy : Ty → Raising
  | .fn ps _ .mayRaise => (ps.raised.map .error).getD .plain
  | .fn _ _ effect => .ofEffect effect
  | _ => .none

/-- The type of the errors, `Never` where there are none. -/
def Raising.errors (raises : Raising) : Ty := if raises.written then raises.type else neverType

/-- Whether a call of a value of the function type `t` may raise. -/
def Ty.callRaises (t : Ty) : Bool := (Raising.ofFnTy t).any

/-- The same with its type replaced as `f` says. -/
def Raising.map (f : Ty → Ty) : Raising → Raising
  | .error t => .error (f t)
  | r => r

instance : Coe Bool Raising := ⟨fun b => if b then .plain else .none⟩
instance : CoeOut Raising Bool := ⟨Raising.any⟩

/-- An operand that records the type `t`: an empty literal of its lists. -/
def typeOperand (t : Ty) : Expr := .list t []

/-- The types that the operands `es` record (`typeOperand`). -/
def operandTypes (es : List Expr) : List Ty :=
  es.filterMap fun | .list t [] => some t | _ => none

/-- The head of a handler as the parser reads it: `except X` for the type that
its operand records, or a handler for the rest, with none, before others.
The handlers after it stand in the other branch. -/
def exceptCall : Name := "$except"

/-- The test that the type of the current error is one of those that its
operands record. -/
def catchCall : Name := "$catch"

/-- The current error, taken by a handler, of the type that its operand
records, or an `Error` with none. -/
def caughtCall : Name := "$caught"

/-- What raises the value of the hidden variable that it is given. -/
def throwCall : Name := "$throw"

/-- A `raise` statement, which makes an `Error` with the text of its operand. -/
def raiseCallee : Name := "$raise"

/-- Whether a call of `f` is how a statement `raise` ends. -/
def raisingCallee (f : Name) : Bool := f == raiseCallee || f == throwCall

/-- What stands after the handlers of a `try` for the types of errors that none of its
handlers takes, which its operands record. -/
def unhandledCall : Name := "$unhandled"

/-- What stands in the handler for the rest when the types of the errors that
reach it, of which its operands record two, have no common type. -/
def noCommonCall : Name := "$noCommon"

/-- What stands after a statement that raises an error of the first type its
operands record in a function that raises the second, to which it does not
convert. -/
def misraisedCall : Name := "$misraised"

/-- What stands in the body of a `try` for errors that its text raises, of the types
that its operands record, and the copy of it that runs does not (`Comptime.ErrorMarks`). -/
def mayRaiseCall : Name := "$mayRaise"

/-- The function that makes an error of the type `u` from one of type `t`. -/
def convertName (t u : Ty) : Name :=
  "$convert " ++ toString (repr t) ++ " to " ++ toString (repr u)

end MojoGrimoire.Core
