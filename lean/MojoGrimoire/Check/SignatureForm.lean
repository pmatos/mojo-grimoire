import MojoGrimoire.Core.Pattern
import MojoGrimoire.Check.Errors

/-!
The signature of a call: what a call needs to know of what it calls (#427).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of a call whose arguments do not bind (`Misbinding`): a wrong
number of arguments, for a missing or an extra one, or a keyword that fills
no parameter. The number of arguments may be right for the first. -/
def _root_.MojoGrimoire.Core.Misbinding.error : Misbinding → CheckError
  | .missing x => .arityMismatch x 1 0
  | .extra => .arityMismatch "" 0 1
  | .unexpected x => .unexpectedKeyword x

/-- What a call needs to know of what it calls, Mojo's signature: the
parameter that takes the receiver of a method, `none` for a function or a
construction; the other parameters; the result; and, for a result that is a
reference, the parameters it points into, Mojo's `ref [a, b]`. `generic`
holds when the result has a generic type, an element of a list: Mojo builds
it in place whatever type it stands for. -/
structure Signature where
  self : Option Param
  params : List Param
  result : Ty
  origin : Option (List Name)
  generic : Bool

/-- The parameters of a signature, its receiver's first. -/
def Signature.allParams (sig : Signature) : List Param :=
  sig.self.toList ++ sig.params

/-- Whether a value of type `t` is a view (#1225), or a list of views of a
text, which holds references to the same place as each of them (#1820). -/
def isView : Ty → Bool
  | .listIter _ (.view _) | .list (.listIter (.struct "$text") (.view _)) => true
  | _ => false

/-- The parameter `prm` as the caller of `fd` meets it: a view whose origin
the result has, `s.origin`, gives the result what it can do to its elements,
as a `ref` parameter does. -/
def originParam (fd : FunDecl) (prm : Param) : Param :=
  if isView prm.ty && fd.origin.any (·.contains prm.name) then { prm with conv := .ref } else prm

/-- The signature of a function or method. Remove the `out` result
(`FunDecl.resultOut`) before separating the receiver from a method's
other inputs. The result can precede the receiver. -/
def funSig (fd : FunDecl) (method : Bool) : Signature :=
  let result := fd.resultOut
  let inputs := match result with
    | some _ => fd.params.filter (·.conv != .out)
    | none => fd.params.map (originParam fd)
  let ps := if method then inputs.tail else inputs
  let self := if method then inputs.head? else none
  match result with
  | some out => ⟨self, ps, out.ty, none, false⟩
  | none => ⟨self, ps, fd.result, fd.origin, false⟩

/-- The error that a program with the fault is rejected for. -/
def _root_.MojoGrimoire.Core.CaseFault.error : CaseFault → CheckError
  | .pattern what => .invalidPattern what
  | .member t x => .unknownAttribute t x
  | .value x => .valueAsType x
  | .type x => .invalidType (.struct x)
  | .untyped => .caseWithoutType
  | .unreferable => .escapingReference "ref"

end MojoGrimoire.Check
