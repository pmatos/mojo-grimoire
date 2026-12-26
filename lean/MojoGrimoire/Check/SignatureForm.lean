import MojoGrimoire.Core.Conditional
import MojoGrimoire.Core.Pattern
import MojoGrimoire.Check.Errors

/-!
The signature of a call: what a call needs to know of what it calls (#427).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of a call whose arguments do not bind (`Misbinding`): a wrong
number of arguments, for a missing or an extra one, or a keyword that fills
no parameter, or `*e` where it cannot stand or with other elements, or a function that does not convert. The number of arguments may be right for the first. -/
def _root_.MojoGrimoire.Core.Misbinding.error : Misbinding → CheckError
  | .missing x => .arityMismatch x 1 0
  | .extra => .arityMismatch "" 0 1
  | .unexpected x => .unexpectedKeyword x
  | .unpack => .badUnpack
  | .elements | .held | .broken false => .typeMismatch .unknown .unknown
  | .broken true => .immutablePlace (.var "")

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
  origin : Option (List OriginPart)
  generic : Bool

/-- The parameters of a signature, its receiver's first. -/
def Signature.allParams (sig : Signature) : List Param :=
  sig.self.toList ++ sig.params

/-- The parameters that the reference a call returns may point into. -/
def Signature.originNames (sig : Signature) : List Name := originRoots (sig.origin.getD [])

/-- Whether a value of type `t` is a view (#1225), or a list of views of a
text, which holds references to the same place as each of them (#1820). -/
def isView : Ty → Bool
  | .listIter _ (.view _) | .list (.listIter (.struct "$text") (.view _)) => true
  | _ => false

/-- Whether what the caller passes to the parameter `prm` says if a reference
that the call returns may change what it refers to: a `ref` parameter, or a
`read` one that takes a view, whose elements the reference is into (#1225). -/
def _root_.MojoGrimoire.Core.Param.passesOn (prm : Param) : Bool :=
  (prm.conv == .ref || prm.conv == .read && isView prm.ty) && prm.name != fixedParam

/-- The signature of a function or method. Remove the `out` result
(`FunDecl.resultOut`) before separating the receiver from a method's
other inputs. The result can precede the receiver. -/
def funSig (fd : FunDecl) (method : Bool) : Signature :=
  let result := fd.resultOut
  let inputs := match result with
    | some _ => fd.params.filter (·.conv != .out)
    | none => fd.params
  let ps := if method then inputs.tail else inputs
  let self := if method then inputs.head? else none
  match result with
  | some out => ⟨self, ps, out.ty, none, false⟩
  | none => ⟨self, ps, fd.result, fd.origin, false⟩

end MojoGrimoire.Check
